import Mathlib.Algebra.BigOperators.Pi
import OrdinalMST.Plane.PlaneSum
import Mathlib.Tactic.LinearCombination

/-! # Integrating currents across vertical cuts -/
noncomputable section
namespace OrdinalMST.Plane.Sweep
open scoped Classical
variable {V I K : Type*} {E : Finset I} {l r : I → V} {a b : V}
  (s : Sweep E l r a b) (J : I → K → ℝ) (D : K → ℝ)

def level (i : I) (k : K) : ℝ :=
  ∑ j ∈ E, if s.below i j then
    J j k * (s.rightOf (s.x (l i)) (r j) - s.rightOf (s.x (l i)) (l j)) else 0

variable (flow : ∀ k, Flux E l r (fun i => J i k) a b (D k))
include flow

theorem at_cut {t : ℝ} (ht : s.Clear t) {i : I} (hi : i ∈ s.active t) :
    s.level J i = ∑ j ∈ s.active t with s.h j t < s.h i t, J j := by
  obtain ⟨ei,il,ir⟩ := Finset.mem_filter.mp hi
  funext k
  let m := s.x (l i)
  let q (v : V) := if s.y v < s.h i (s.x v) then s.rightOf m v - s.rightOf t v else 0
  have off (v : V) (hv : s.x v ≤ m ∨ t ≤ s.x v) : s.rightOf m v - s.rightOf t v = 0 := by
    rcases hv with h|h
    · simp [rightOf, not_lt.mpr h, not_lt.mpr (h.trans il.le)]
    · simp [rightOf, lt_of_le_of_ne h (ht v).symm, show m < s.x v from il.trans_le h]
  have off' (v : V) (hv : s.x v ≤ m ∨ t ≤ s.x v) : q v = 0 := by simp [q,off v hv]
  have scalar := flow k q
  rw [off' a (Or.inl (s.start _)),off' b (Or.inr (ir.le.trans (s.finish _))),
    sub_self,mul_zero] at scalar
  have point (j : I) (hj : j ∈ E) (v : V) (hv : v = l j ∨ v = r j) :
      q v = if s.below i j then s.rightOf m v - s.rightOf t v else 0 := by
    by_cases h : s.x v ≤ m ∨ t ≤ s.x v
    · simp [off' v h, off v h]
    · push_neg at h
      simp only [q, s.endpoint i ei j hj v hv h.1 (h.2.trans ir)]
  rw [Finset.sum_apply, Finset.sum_filter, active, Finset.sum_filter]
  unfold level
  apply sub_eq_zero.mp
  rw [← Finset.sum_sub_distrib]
  refine Eq.trans ?_ scalar
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [point j hj (r j) (.inr rfl), point j hj (l j) (.inl rfl)]
  have across' := s.across ht hj
  simp only [active, Finset.mem_filter, hj, true_and] at across'
  by_cases act : s.x (l j) < t ∧ t < s.x (r j)
  · rw [if_pos act] at across' ⊢
    simp only [s.order i ei j hj t il ir act.1 act.2, m]
    split
    · linear_combination J j k * across'
    · ring
  · rw [if_neg act] at across' ⊢
    dsimp only [m]
    split
    · linear_combination J j k * across'
    · ring

theorem flux_step {t : ℝ} (ht : s.Clear t) (f : (K → ℝ) → ℝ) :
    ∑ i ∈ E, (f (s.level J i + J i) - f (s.level J i)) *
      (s.rightOf t (r i) - s.rightOf t (l i)) =
    (f D - f 0) * (s.rightOf t b - s.rightOf t a) := by
  have cut : (∑ i ∈ E, (f (s.level J i + J i) - f (s.level J i)) *
      (s.rightOf t (r i) - s.rightOf t (l i))) =
      ∑ i ∈ s.active t, (f (s.level J i + J i) - f (s.level J i)) := by
    rw [active, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [s.across ht hi]
    simp [active, hi, mul_ite]
  rw [cut]
  have inj : Set.InjOn (fun i => s.h i t) ↑(s.active t) := by
    intro i hi j hj eq
    obtain ⟨ei,il,ir⟩ := Finset.mem_filter.mp hi
    obtain ⟨ej,jl,jr⟩ := Finset.mem_filter.mp hj
    exact Classical.byContradiction fun h => s.disjoint i ei j ej h t il ir jl jr eq
  have out : (∑ i ∈ s.active t, (f (s.level J i + J i) - f (s.level J i))) =
      f (∑ i ∈ s.active t, J i) - f 0 := by
    refine Eq.trans ?_ (telescope _ _ inj J f)
    exact Finset.sum_congr rfl fun i hi => by rw [s.at_cut J D flow ht hi]
  rw [out]
  have vals (k : K) : (∑ i ∈ s.active t, J i) k = D k * (s.rightOf t b - s.rightOf t a) := by
    rw [Finset.sum_apply]
    exact s.cut_sum _ (flow k) ht
  have cases : s.rightOf t b - s.rightOf t a = 0 ∨ s.rightOf t b - s.rightOf t a = 1 := by
    unfold rightOf
    split <;> split <;> norm_num
    all_goals linarith [s.start b]
  rcases cases with h|h
  · have hh : ∑ i ∈ s.active t, J i = 0 := funext fun k => by simp [vals k, h]
    rw [h,hh,mul_zero,sub_self]
  · have hh : ∑ i ∈ s.active t, J i = D := funext fun k => by simp [vals k, h]
    rw [h,hh,mul_one]

end OrdinalMST.Plane.Sweep
end
