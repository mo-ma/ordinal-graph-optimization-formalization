import OrdinalMST.Priority.Accounting
import OrdinalMST.Priority.Binary.Rows

/-! # Padding a leaf with copies of one of its two sites

This lets the construction use every sufficiently large cardinality.
The copies become distinct under the final perturbation.
-/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical

variable {V : Type*} {A : Finset V} {u a : V}

def leaf (u : V) : Table V where
  d x y := if (x = u ↔ y = u) then 0 else 1
  tag _ _ := 0

theorem leaf_on (hu : u ∈ A) (ha : a ∈ A) (ne : u ≠ a) : Antipodal (leaf u) A 1 where
  zero := by intros; simp [leaf]
  sym := by intro x y _ _; simp [leaf, iff_comm (a := x = u)]
  tags := by intros; rfl
  tri := by
    intro x y z _ _ _
    by_cases h : x = u <;> by_cases k : y = u <;> by_cases l : z = u <;> simp [leaf,h,k,l]
  diam := by intro x y _ _; simp [leaf]; split <;> decide
  far := by
    intro x hx
    by_cases h : x = u
    · exact ⟨a,ha,by simp [leaf,h,ne.symm]⟩
    · exact ⟨u,hu,by simp [leaf,h]⟩

variable [PseudoMetricSpace V] {p : V → V → ℕ} {δ : ℝ}

theorem leaf_cost (hu : u ∈ A) (ha : a ∈ A) (ne : u ≠ a)
    (r : Realizes (leaf u) p A δ) : Budget A (1 + A.card * δ) := by
  let T := A.image (fun x => (x,a))
  have path (x) (h : x ∈ A) : EdgesReach T.toList x a :=
    step (e := (x,a)) (Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨x,h,rfl⟩))
  refine ⟨T,fun x hx y hy => (path x hx).trans (back (path y hy)),?_⟩
  unfold T
  rw [Finset.sum_image (by intro x _ y _ h; exact congrArg Prod.fst h)]
  calc
    _ ≤ ∑ x ∈ A, ((if x = u then 1 else 0 : ℝ) + δ) := by
      apply Finset.sum_le_sum
      intro x hx
      change dist x a ≤ _
      have h := r.high hx ha
      by_cases e : x = u <;> simpa [leaf,e,ne.symm] using h
    _ = _ := by simp [Finset.sum_add_distrib, hu]

theorem leaf_charge (σ : Scan V) (hu : u ∈ A) (ha : a ∈ A) (ne : u ≠ a)
    (r : Realizes (leaf u) p A δ) (cl : Closed A) : Charged σ A 1 := by
  obtain ⟨x,hx,hmin⟩ := (A.erase u).exists_min_image (σ.rank u)
    ⟨a, Finset.mem_erase.mpr ⟨ne.symm,ha⟩⟩
  obtain ⟨xn,xm⟩ := Finset.mem_erase.mp hx
  have ac : Accepted σ.rank u x := by
    intro h
    have stay (y) (path : Before σ.rank (σ.rank u x) u y) : y = u := by
      induction path with
      | refl => rfl
      | @tail z t _ lt ih =>
        subst z
        by_contra hn
        by_cases ht : t ∈ A
        · exact lt.not_ge (hmin t (Finset.mem_erase.mpr ⟨hn,ht⟩))
        exact lt.not_ge (σ.legal.earlier xn.symm (Ne.symm hn) (cl hu xm ht xn.symm)).le
    exact xn (stay x h)
  exact (single_charge ac hu xm).mono (by simpa [leaf,xn] using r.low hu xm)

end OrdinalMST.Priority
end
