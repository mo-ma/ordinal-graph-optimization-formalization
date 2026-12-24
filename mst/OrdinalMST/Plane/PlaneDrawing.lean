import Mathlib.Topology.Algebra.Ring.Real
import OrdinalMST.Plane.PlaneSweep
import Mathlib.Topology.Order.IntermediateValue

/-! # From a plane drawing by x-monotone arcs to the sweep -/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical

variable {V I : Type*} {B : Finset I} {l r : I → V}

/-- Graphs of continuous functions, with distinct vertex abscissae.
Only the part on the closed interval between endpoints is used. -/
structure Drawing (B : Finset I) (l r : I → V) where
  x : V → ℝ
  y : V → ℝ
  h : I → ℝ → ℝ
  inj : Function.Injective x
  lr : ∀ i ∈ B, x (l i) < x (r i)
  cont : ∀ i ∈ B, Continuous (h i)
  left : ∀ i ∈ B, h i (x (l i)) = y (l i)
  right : ∀ i ∈ B, h i (x (r i)) = y (r i)
  apart : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → ∀ t,
    x (l i) < t → t < x (r i) → x (l j) ≤ t → t ≤ x (r j) → h i t ≠ h j t

namespace Drawing
variable (d : Drawing B l r)

def lower (i j : I) := ∃ u, d.x (l i) < u ∧ u < d.x (r i) ∧
  d.x (l j) ≤ u ∧ u ≤ d.x (r j) ∧ d.h j u < d.h i u

theorem lower_iff (i : I) (ei : i ∈ B) (j : I) (ej : j ∈ B) (t : ℝ)
    (il : d.x (l i) < t) (ir : t < d.x (r i))
    (jl : d.x (l j) ≤ t) (jr : t ≤ d.x (r j)) :
    d.lower i j ↔ d.h j t < d.h i t := by
  refine ⟨?_, fun h => ⟨t,il,ir,jl,jr,h⟩⟩
  rintro ⟨u,hl,hr,kl,kr,hu⟩
  have ne : i ≠ j := fun eq => hu.ne (by rw [eq])
  by_contra! ht
  let f := fun v => d.h i v - d.h j v
  have hc : Continuous f := (d.cont i ei).sub (d.cont j ej)
  have ht' : f t ≤ 0 := sub_nonpos.mpr ht
  have hu' : 0 ≤ f u := sub_nonneg.mpr hu.le
  rcases le_total t u with h|h
  · obtain ⟨v,⟨a,b⟩,eq⟩ := intermediate_value_Icc h hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f t) (f u) from ⟨ht',hu'⟩)
    exact d.apart i ei j ej ne v (il.trans_le a) (b.trans_lt hr) (jl.trans a) (b.trans kr)
      (sub_eq_zero.mp eq)
  · obtain ⟨v,⟨a,b⟩,eq⟩ := intermediate_value_Icc' h hc.continuousOn
      (show (0 : ℝ) ∈ Set.Icc (f t) (f u) from ⟨ht',hu'⟩)
    exact d.apart i ei j ej ne v (hl.trans_le a) (b.trans_lt ir) (kl.trans a) (b.trans jr)
      (sub_eq_zero.mp eq)

def sweep {a b : V} (start : ∀ v, d.x a ≤ d.x v) (finish : ∀ v, d.x v ≤ d.x b) :
    Sweep B l r a b where
  x := d.x
  y := d.y
  h := d.h
  inj := d.inj
  start := start
  finish := finish
  lr := d.lr
  disjoint := fun i hi j hj ne t a b c e => d.apart i hi j hj ne t a b c.le e.le
  below := d.lower
  order := fun i hi j hj t a b c e => d.lower_iff i hi j hj t a b c.le e.le
  endpoint := by
    intro i ei j ej v hv h₁ h₂
    rcases hv with rfl|rfl
    · rw [d.lower_iff i ei j ej _ h₁ h₂ le_rfl (d.lr j ej).le, d.left j ej]
    · rw [d.lower_iff i ei j ej _ h₁ h₂ (d.lr j ej).le le_rfl, d.right j ej]

end Drawing

end OrdinalMST.Plane
end
