import OrdinalMST.General.Runs.Assembly

/-!
# Assembling many independent comparison-chain updates

Each packet covers an interval of the original chain. Joining two
adjacent intervals decreases the number of packets. When no such pair
remains, coverage and disjointness force the two exterior sites of
every run to be outside the component. We can then exhaust all the
runs independently. The induction is over packet count, without any
ordering requirement on the component's list.
-/

noncomputable section
namespace OrdinalMST

namespace Packet

variable {V : Type*} [PseudoMetricSpace V]

def separate (p q : Packet V) := ∀ v, p.owns v → ¬ q.owns v

theorem separate_symm {p q : Packet V} (h : separate p q) : separate q p :=
  fun v x y => h v y x

theorem separate_of_ne {ps : List (Packet V)} {p q : Packet V}
    (hs : ps.Pairwise separate) (hp : p ∈ ps) (hq : q ∈ ps) (hne : p ≠ q) :
    separate p q := by
  induction ps with
  | nil => cases hp
  | cons a ps ih =>
    obtain ⟨h, hs⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hp with rfl | hp <;> rcases List.mem_cons.mp hq with rfl | hq
    · exact False.elim (hne rfl)
    · exact h _ hq
    · exact separate_symm (h _ ((List.mem_cons.mp hp).resolve_left hne))
    · exact ih hs hp hq

theorem extract_pair {ps : List (Packet V)} {p q : Packet V}
    (hp : p ∈ ps) (hq : q ∈ ps) (hne : p ≠ q) :
    ∃ ds, ps.Perm (p :: q :: ds) := by
  obtain ⟨as,bs,h⟩ := List.append_of_mem hp
  have f : ps.Perm (p :: (as ++ bs)) := h.symm ▸ List.perm_middle
  have g : q ∈ as ++ bs :=
    (List.mem_cons.mp (f.mem_iff.mp hq)).resolve_left (Ne.symm hne)
  obtain ⟨cs,ds,h'⟩ := List.append_of_mem g
  rw [h'] at f
  exact ⟨cs ++ ds, f.trans (.cons _ List.perm_middle)⟩

end Packet

namespace RootedTree
open Packet

variable {V : Type*} [PseudoMetricSpace V] [Fintype V] (T : RootedTree V)

/-- Interface for local interval geometry on a single fixed chain.
These hypotheses will be instantiated by the indexed chain construction. -/
structure ChainKit where
  good : Packet V → Prop
  first : ∀ v, v ≠ T.root → good (T.firstPacket v)
  lastOwn : ∀ {p}, good p → p.owns p.piece.last
  prevOut : ∀ {p}, good p → ¬ p.owns p.piece.prev
  firstOwn : ∀ {p}, good p → ∃ v, p.owns v ∧ T.parent v = p.piece.prev
  nonroot : ∀ {p v}, good p → p.owns v → v ≠ T.root
  owner : ∀ {p v}, good p → p.owns v → T.owner v = T.owner p.piece.last
  prev : ∀ {p v}, good p → p.owns v → ¬ p.owns (T.parent v) → p.piece.prev = T.parent v
  last : ∀ {p v j}, good p → p.owns v → j ≠ T.root →
    T.parent j = v → T.owner j = T.owner v → ¬ p.owns j → p.piece.last = v
  afterOut : ∀ {p j}, good p → j ≠ T.root → T.parent j = p.piece.last →
    T.owner j = T.owner p.piece.last → ¬ p.owns j
  fuse : ∀ {p q}, good p → good q → p.piece.last = q.piece.prev →
    T.owner p.piece.last = T.owner q.piece.last →
    ∃ z, good z ∧ (∀ v, z.owns v ↔ p.owns v ∨ q.owns v) ∧
      ∀ rest, Repack (p :: q :: rest) (z :: rest)
  finish : ∀ {p} {C : V → Prop}, good p → ¬ C p.piece.prev →
    (∀ j, j ≠ T.root → T.parent j = p.piece.last →
      T.owner j = T.owner p.piece.last → ¬ C j) →
    ∃ z, good z ∧ T.Sound C z ∧ (∀ v, z.owns v ↔ p.owns v) ∧
      ∀ rest, Repack (p :: rest) (z :: rest)

namespace ChainKit
variable {T} (K : T.ChainKit) {C : V → Prop} {ps : List (Packet V)}

def Shape (_ : V → Prop) (ps : List (Packet V)) :=
  (∀ p ∈ ps, K.good p) ∧ ps.Pairwise separate

def Touch (T : RootedTree V) (p q : Packet V) :=
  p.piece.last = q.piece.prev ∧ T.owner p.piece.last = T.owner q.piece.last

/-- If the left neighbor is in C it too must be live on the same chain.
It cannot be the chain top, because the packet itself is live. -/
theorem left_out (shape : K.Shape C ps)
    (cover : ∀ v, covers ps v ↔ C v ∧ ¬ C (T.top v))
    (stop : ∀ p ∈ ps, ∀ q ∈ ps, ¬ Touch T p q)
    (p : Packet V) (hp : p ∈ ps) : ¬ C p.piece.prev := by
  intro h
  have gp := shape.1 p hp
  obtain ⟨v,hv,ep⟩ := K.firstOwn gp
  rw [← ep] at h
  have ht := ((cover v).mp ⟨p,hp,hv⟩).2
  have hn : T.owner v ≠ v := by
    intro e
    apply ht
    rw [top,e]
    exact h
  have ho := T.owner_parent (K.nonroot gp hv) hn
  have ht' : T.top (T.parent v) = T.top v := by rw [top,top,ho]
  obtain ⟨q,hq,own⟩ := (cover (T.parent v)).mpr ⟨h,by rw [ht']; exact ht⟩
  have ne : p ≠ q := by
    intro e
    subst q
    exact K.prevOut gp (ep ▸ own)
  have gq := shape.1 q hq
  have away : ¬ q.owns v := separate_of_ne shape.2 hp hq ne v hv
  have eq := K.last gq own (K.nonroot gp hv) rfl ho.symm away
  apply stop q hq p hp
  exact ⟨eq.trans ep, by rw [eq,ho,K.owner gp hv]⟩

theorem right_out (shape : K.Shape C ps)
    (cover : ∀ v, covers ps v ↔ C v ∧ ¬ C (T.top v))
    (stop : ∀ p ∈ ps, ∀ q ∈ ps, ¬ Touch T p q)
    (p : Packet V) (hp : p ∈ ps) (j : V) (hj : j ≠ T.root)
    (par : T.parent j = p.piece.last) (owner : T.owner j = T.owner p.piece.last) :
    ¬ C j := by
  intro h
  have gp := shape.1 p hp
  have ht := ((cover _).mp ⟨p,hp,K.lastOwn gp⟩).2
  have ht' : T.top j = T.top p.piece.last := by rw [top,top,owner]
  obtain ⟨q,hq,own⟩ := (cover j).mpr ⟨h,by rw [ht']; exact ht⟩
  have away := K.afterOut gp hj par owner
  have ne : p ≠ q := fun e => away (e.symm ▸ own)
  have gq := shape.1 q hq
  have out : ¬ q.owns (T.parent j) := by
    rw [par]
    exact separate_of_ne shape.2 hp hq ne _ (K.lastOwn gp)
  apply stop p hp q hq
  exact ⟨((K.prev gq own out).trans par).symm, owner.symm.trans (K.owner gq own)⟩

end ChainKit
end RootedTree
end OrdinalMST
end
