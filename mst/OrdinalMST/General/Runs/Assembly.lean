import OrdinalMST.General.Runs.Packets

/-!
# Reduction to joining the surviving runs on comparison chains

Coverage of every live occurrence is proved by induction, separately
from the analytic argument. The regrouping operation concerns
only lists after all their newly retired runs have been deleted.
-/

noncomputable section
namespace OrdinalMST.RootedTree
open scoped Classical
open Packet

variable {V : Type*} [PseudoMetricSpace V] [Fintype V] (T : RootedTree V)

def firstPacket (v : V) : Packet V := ⟨T.single v, T.firstPiece v, Eq v⟩

def startList (v : V) : List (Packet V) :=
  if v = T.root then [] else [T.firstPacket v]

/-- No empty packets. The represented sites share their chain top,
and have a witness in this run with the current exterior neighbors. -/
structure Sound (C : V → Prop) (p : Packet V) : Prop where
  occupied : ∃ v, p.owns v
  mark : p.piece.mark ≤ 2 * p.run.R
  top : ∀ v, p.owns v → p.piece.top = T.top v
  valid : ∀ v, p.owns v → T.Witness C v p.run

/-- An auxiliary geometric invariant can encode adjacency, retained
coordinates or other data needed to perform subsequent joins. -/
abbrev Invariant (V : Type*) [PseudoMetricSpace V] :=
  (V → Prop) → List (Packet V) → Prop

structure Packed (Q : Invariant V) (C : V → Prop) (ps : List (Packet V)) : Prop where
  exactSites : ∀ v, covers ps v ↔ C v ∧ ¬ C (T.top v)
  sound : ∀ p ∈ ps, T.Sound C p
  shape : Q C ps

variable {T} {Q : Invariant V} {C D : V → Prop} {ps qs : List (Packet V)}

theorem Packed.initial (x : V) (hq : Q (Eq x) (T.startList x)) :
    T.Packed Q (Eq x) (T.startList x) := by
  refine ⟨?_,?_,hq⟩
  · intro v
    by_cases h : x = T.root
    · subst x
      by_cases hv : T.root = v
      · subst v
        simp [covers,startList,top,T.owner_root,T.fixed]
      · simp [covers,startList,hv]
    · have ht : x ≠ T.top x := fun e => (T.top_down h).ne (congrArg T.depth e.symm)
      by_cases hv : x = v
      · subst v
        simp [covers,startList,h,firstPacket,ht]
      · simp [covers,startList,h,firstPacket,hv]
  · intro p hp
    by_cases h : x = T.root
    · simp [startList,h] at hp
    have ee : p = T.firstPacket x := by simpa [startList,h] using hp
    subst p
    refine ⟨⟨x,rfl⟩,T.single_marker h,?_,?_⟩
    · intro i hi
      change x = i at hi
      subst i
      rfl
    · intro i hi
      change x = i at hi
      subst i
      obtain ⟨u,hu,hw⟩ := T.atom_cover x x rfl (fun e => (T.top_down h).ne (congrArg T.depth (Eq.symm e)))
      have eu : u = T.single x := by simpa [atom,h] using hu
      rw [eu] at hw
      exact hw

omit [Fintype V] in
private theorem keep_mem {p : Packet V} :
    p ∈ keep C ps ↔ p ∈ ps ∧ ¬ C p.piece.top := by
  simp [keep]

theorem Packed.keep_iff (hp : T.Packed Q C ps) (hq : T.Packed Q D qs) (v : V) :
    covers (keep (fun i => C i ∨ D i) (ps ++ qs)) v ↔
      (C v ∨ D v) ∧ ¬ (C (T.top v) ∨ D (T.top v)) := by
  have topEq : ∀ p ∈ ps ++ qs, p.owns v → p.piece.top = T.top v := by
    intro p h
    rcases List.mem_append.mp h with h | h
    · exact (hp.sound _ h).top v
    · exact (hq.sound _ h).top v
  constructor
  · rintro ⟨p,h,own⟩
    obtain ⟨mem,ho⟩ := keep_mem.mp h
    rw [topEq _ mem own] at ho
    have hc : covers (ps ++ qs) v := ⟨p,mem,own⟩
    rw [covers_append,hp.exactSites,hq.exactSites] at hc
    exact ⟨hc.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),ho⟩
  · rintro ⟨hv,hn⟩
    have hc : covers (ps ++ qs) v := by
      rw [covers_append,hp.exactSites,hq.exactSites]
      exact hv.elim (fun h => Or.inl ⟨h,fun x => hn (Or.inl x)⟩)
        (fun h => Or.inr ⟨h,fun x => hn (Or.inr x)⟩)
    obtain ⟨p,mem,own⟩ := hc
    refine ⟨p,keep_mem.mpr ⟨mem,?_⟩,own⟩
    rw [topEq _ mem own]
    exact hn

/-- The local geometric construction of Regroup. It only joins
survivors. Neither retirement, coverage nor costs are assumptions
on the returned packet list. -/
structure Assembly (T : RootedTree V) where
  shape : Invariant V
  initial : ∀ v, shape (Eq v) (T.startList v)
  regroup : ∀ {C D ps qs}, T.Packed shape C ps → T.Packed shape D qs →
    (∀ i, C i → ¬ D i) →
    let U := fun i => C i ∨ D i
    ∃ rs, Repack (keep U (ps ++ qs)) rs ∧ (∀ p ∈ rs, T.Sound U p) ∧ shape U rs

namespace Assembly

variable (A : T.Assembly)

def ready (c : Cluster V) : Prop :=
  ∃ ps, T.Packed A.shape c.side ps ∧ c.live = ps.map run ∧ c.parts = ps.map piece

def rules (σ : Scan V) : T.LocalRules σ where
  ready := A.ready
  init v := by
    refine ⟨T.startList v, Packed.initial v (A.initial v), ?_, ?_⟩ <;>
      by_cases h : v = T.root <;> simp [atom,startList,h,firstPacket]
  cover := by
    rintro a ⟨ps,hp,el,_⟩ v hv ht
    obtain ⟨p,hmem,ho⟩ := (hp.exactSites v).mpr ⟨hv,ht⟩
    rw [el]
    exact ⟨p.run,List.mem_map_of_mem hmem,(hp.sound p hmem).valid v ho⟩
  done := by
    rintro a ⟨ps,hp,_,ep⟩ hall
    have h : ps = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro p hmem
      obtain ⟨v,hv⟩ := (hp.sound p hmem).occupied
      obtain ⟨here,away⟩ := (hp.exactSites v).mp ⟨p,hmem,hv⟩
      exact away (hall v here _)
    simp [ep,h]
  update := by
    rintro a b ⟨ps,hp,el,ep⟩ ⟨qs,hq,fl,fp⟩ hsep
    let U := fun i => a.side i ∨ b.side i
    let r := decide (a.side T.root) || decide (b.side T.root)
    obtain ⟨rs,repack,sound,shape⟩ := A.regroup hp hq hsep
    have packed : T.Packed A.shape U rs := by
      refine ⟨?_,sound,shape⟩
      exact fun v => (repack.sites v).symm.trans (hp.keep_iff hq v)
    have hm : ∀ p ∈ ps ++ qs, p.piece.mark ≤ 2*p.run.R := by
      intro p h
      rcases List.mem_append.mp h with h | h
      · exact (hp.sound _ h).mark
      · exact (hq.sound _ h).mark
    obtain ⟨k,t,f⟩ := Packet.retire U (ps ++ qs) hm σ.rank (T.Covered σ.rank) r
    obtain ⟨d,t',f'⟩ := repack.traces σ.rank (T.Covered σ.rank) r
    let c : Cluster V := ⟨U,rs.map run,rs.map piece⟩
    have er : c.block T.root = ⟨r,rs.map run⟩ := by
      simp [c, Cluster.block, r,U]
    refine ⟨c,d,k,⟨rs,packed,rfl,rfl⟩,rfl,?_,?_⟩
    · rw [el,fl,er]
      simpa only [List.map_append,List.append_nil,zero_add,add_zero] using t.seq t'
    · rw [ep,fp]
      simpa only [c,List.map_append,zero_add,add_zero] using f.seq f'

end Assembly
end OrdinalMST.RootedTree
end
