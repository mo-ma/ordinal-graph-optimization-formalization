import OrdinalMST.Priority.Binary.Join
import Mathlib.Data.Fintype.Prod

/-! # Adapting each split to a previously fixed priority -/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical

theorem choose_join {V : Type*} [Fintype V] {p : V → V → ℕ} {A B : Finset V}
    {L : ℕ} {f g : Table V} (hp : Fixed p) (hL : 0 < L)
    (hA : A.Nonempty) (hB : B.Nonempty) (dis : Disjoint A B)
    (hf : Antipodal f A L) (hg : Antipodal g B L) :
    ∃ j : Join p L A B, j.f = f ∧ j.g = g := by
  obtain ⟨⟨u,v⟩, he, hmin⟩ := (A ×ˢ B).exists_min_image (fun e => p e.1 e.2)
    (hA.product hB)
  obtain ⟨hu,hv⟩ : u ∈ A ∧ v ∈ B := Finset.mem_product.mp he
  obtain ⟨a,ha⟩ := hf.last hp hL hu
  obtain ⟨b,hb⟩ := hg.last hp hL hv
  have ne {x y} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
    fun e => Finset.disjoint_left.mp dis hx (e.symm ▸ hy)
  have win : p u v < p a b := by
    refine lt_of_le_of_ne (hmin (a,b) (Finset.mem_product.mpr ⟨ha.mem,hb.mem⟩)) ?_
    intro h
    rcases hp.distinct (ne hu hv) (ne ha.mem hb.mem) h with h|h
    · exact ha.ne h.1
    · exact ne hu hb.mem h.1
  let w := fun e : V × V => max (f.tag e.1 e.2) (g.tag e.1 e.2)
  let k := Finset.univ.sup w
  have bound (x y : V) : max (f.tag x y) (g.tag x y) ≤ k :=
    Finset.le_sup (f := w) (Finset.mem_univ (x,y))
  exact ⟨⟨f,g,hf,hg,dis,u,v,a,b,hu,hv,ha,hb,win,k+1,
    fun x y => Nat.lt_succ_of_le ((le_max_left _ _).trans (bound x y)),
    fun x y => Nat.lt_succ_of_le ((le_max_right _ _).trans (bound x y))⟩,rfl,rfl⟩

end OrdinalMST.Priority
end
