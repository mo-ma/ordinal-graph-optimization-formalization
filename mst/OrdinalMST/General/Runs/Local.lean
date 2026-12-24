import OrdinalMST.General.Runs.Clusters
import OrdinalMST.Core.Scan
import OrdinalMST.General.Chains.Reroot

/-!
# A local sufficient condition for the refined theorem

The area and local maintenance problems are independent. The maintenance
proof needs no height lower bound, and the price proof does not require
any information about how two different components are combined.
-/

noncomputable section

namespace OrdinalMST.RootedTree
open scoped Classical

variable {V : Type*} [PseudoMetricSpace V] [Fintype V] (T : RootedTree V)

/-- A sufficient invariant on an individual component. The update after
combining components has no further accepted edges. Its two views agree
on the size of each aggregate debit and credit. -/
structure LocalRules (σ : Scan V) where
  ready : Cluster V → Prop
  init : ∀ v, ready (T.atom v)
  cover : ∀ a, ready a → ∀ v, a.side v → ¬ a.side (T.top v) →
    ∃ u ∈ a.live, T.Witness a.side v u
  done : ∀ a, ready a → (∀ v, a.side v → ∀ i, a.side i) → a.parts = []
  update : ∀ a b, ready a → ready b → Cluster.apart a b →
    ∃ (c : Cluster V) (d k : ℝ), ready c ∧ (c.side = fun i => a.side i ∨ b.side i) ∧
    Trace σ.rank (T.Covered σ.rank)
      [⟨decide (a.side T.root) || decide (b.side T.root), a.live ++ b.live⟩]
      [c.block T.root] [] d k ∧
    Flow (a.parts ++ b.parts) c.parts d k

variable {T} {σ : Scan V}

omit [Fintype V] [PseudoMetricSpace V] in
private theorem frame_trace {cs ds : Forest} {es : List (V × V)} {d b : ℝ}
    {r : V → V → ℕ} {P : V → V → List Run → Prop}
    (tr : Trace r P cs ds es d b) (rest : Forest) :
    Trace r P (cs ++ rest) (ds ++ rest) es d b := by
  induction tr with
  | perm h => exact .perm (h.append_right _)
  | runs h => exact .runs h
  | shorten h => exact .shorten h
  | join h => exact .join h
  | retire h => exact .retire h
  | merge h ho hl hr => exact .merge h ho hl hr
  | seq _ _ h k => exact .seq h k

omit [Fintype V] in
private theorem frame_flow {cs ds : List (Piece V)} {d b : ℝ}
    (fl : Flow cs ds d b) (rest : List (Piece V)) :
    Flow (cs ++ rest) (ds ++ rest) d b := by
  induction fl with
  | perm h => exact .perm (h.append_right _)
  | shorten h => exact .shorten h
  | join h k l => exact .join h k l
  | retire => exact .retire
  | seq _ _ h k => exact .seq h k

namespace LocalRules
variable (K : T.LocalRules σ)

private def Inv (R : V → V → Prop) (es : List (V × V)) : Prop :=
  ∃ (cs : List (Cluster V)) (d b : ℝ), Cluster.Partition R cs ∧
    (∀ c ∈ cs, K.ready c) ∧
    Trace σ.rank (T.Covered σ.rank) T.initial (T.erase cs) es d b ∧
    Flow T.pieces (cs.flatMap Cluster.parts) d b

private theorem start : K.Inv Eq [] := by
  refine ⟨T.atoms,0,0,T.atoms_partition,?_,?_,?_⟩
  · intro c hc
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
    exact K.init v
  · rw [T.erase_atoms]
    exact .perm (List.Perm.refl _)
  · rw [T.parts_atoms]
    exact .perm (List.Perm.refl _)

private theorem covers {a : Cluster V} {x y : V} (ha : K.ready a)
    (he : a.side = Before σ.rank (σ.rank x y) x)
    (hr : decide (a.side T.root) = false) : T.Covered σ.rank x y a.live := by
  have hh : ¬ a.side T.root := of_decide_eq_false hr
  unfold Covered
  rw [← he]
  exact ⟨hh,K.cover _ ha⟩

private theorem step {x y : V} {es : List (V × V)}
    (acc : Accepted σ.rank x y) (inv : K.Inv (Before σ.rank (σ.rank x y)) es) :
    K.Inv (Before σ.rank (σ.rank x y+1)) (es ++ [(x,y)]) := by
  obtain ⟨cs,d,b,hp,ready,tr,fl⟩ := inv
  obtain ⟨a,z,ds,perm,ea,ez⟩ := Cluster.extract acc hp
  have part := hp.perm perm
  have hall : ∀ c ∈ a :: z :: ds, K.ready c := fun c h => ready c (perm.mem_iff.mpr h)
  have ha := hall a List.mem_cons_self
  have hz := hall z (List.mem_cons_of_mem _ List.mem_cons_self)
  have sep := (List.pairwise_cons.mp part.2.2).1 z List.mem_cons_self
  obtain ⟨c,e,k,hc,ec,localTr,localFl⟩ := K.update a z ha hz sep
  refine ⟨c :: ds,d+e,b+k,Cluster.combine acc part ea ez ec,?_,?_,?_⟩
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | h
    · exact hc
    · exact hall i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  · have one : ¬ (decide (a.side T.root) = true ∧ decide (z.side T.root) = true) :=
      fun h => sep _ (of_decide_eq_true h.1) (of_decide_eq_true h.2)
    have ez' : z.side = Before σ.rank (σ.rank y x) y := by rw [σ.legal.symm y x, ez]
    have m := Trace.merge (cs := T.erase ds) acc one (K.covers ha ea) (K.covers hz ez')
    have p : Trace σ.rank (T.Covered σ.rank) (T.erase cs) (T.erase (a :: z :: ds)) [] 0 0 :=
      .perm (perm.map _)
    have s := frame_trace localTr (T.erase ds)
    have combineTr := (tr.seq p).seq (m.seq s)
    simpa only [List.append_nil, add_zero, zero_add] using combineTr
  · have p : Flow (cs.flatMap Cluster.parts) ((a :: z :: ds).flatMap Cluster.parts) 0 0 :=
      .perm (perm.flatMap_right _)
    have s := frame_flow localFl (ds.flatMap Cluster.parts)
    simpa only [List.flatMap_cons, List.append_assoc, add_zero] using (fl.seq p).seq
      (show Flow ((a :: z :: ds).flatMap Cluster.parts) ((c :: ds).flatMap Cluster.parts) e k
        from by simpa only [List.flatMap_cons, List.append_assoc] using s)

include K in
/-- Whole-scan realization follows by induction over the ranked pairs.
The two local update lists may be placed in any surrounding forest. -/
theorem realizes : T.Realized σ := by
  obtain ⟨cs,d,b,hp,ready,tr,fl⟩ := σ.fold_output K.Inv K.start K.step
  have empty : cs.flatMap Cluster.parts = [] := by
    apply List.flatMap_eq_nil_iff.mpr
    intro c hc
    apply K.done c (ready c hc)
    intro v hv
    rw [hp.1 c hc v hv]
    exact fun _ => trivial
  rw [empty] at fl
  exact ⟨T.erase cs,d,b,tr,fl⟩

end LocalRules

end OrdinalMST.RootedTree

end
