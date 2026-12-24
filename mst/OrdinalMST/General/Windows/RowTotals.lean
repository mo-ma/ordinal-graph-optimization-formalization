import OrdinalMST.General.Windows.Samples
import OrdinalMST.General.Windows.Rows

/-!
# Summing the clipped row estimates

All sums here use the midpoint rule on a finite partition with explicit
breakpoints for the comparison functions. The positive ranges may have
independent partitions. This file does not identify horizontal and
vertical sums for the underlying two-dimensional region.
-/

noncomputable section
namespace OrdinalMST.Balance

namespace Mesh

variable {a b : ℝ}

theorem mono (q : Mesh a b) {f g : ℝ → ℝ}
    (h : ∀ t, a < t → t < b → f t ≤ g t) : q.eval f ≤ q.eval g := by
  induction q with
  | @segment a b hab =>
    simp only [eval]
    rcases eq_or_lt_of_le hab with he | ht
    · subst b
      simp
    exact mul_le_mul_of_nonneg_left (h _ (by linarith : a < (a+b)/2) (by linarith))
      (sub_nonneg.mpr hab)
  | split l r hl hr =>
    exact add_le_add (hl (fun t ha hb => h t ha (hb.trans_le r.ordered)))
      (hr (fun t ha hb => h t (l.ordered.trans_lt ha) hb))

theorem sub (q : Mesh a b) (f g : ℝ → ℝ) :
    q.eval (fun t => f t - g t) = q.eval f - q.eval g := by
  induction q with
  | segment _ => simp only [eval, mul_sub]
  | split _ _ ih jh => simp only [eval, ih, jh]; ring

theorem affine (q : Mesh a b) (s c : ℝ) :
    q.eval (fun t => s*t + c) = s * (b^2 - a^2)/2 + c*(b-a) := by
  induction q with
  | segment _ => rw [eval]; ring
  | split _ _ ih jh => rw [eval, ih, jh]; ring

end Mesh

variable {z U M : ℝ}

/-- Exact sum of the baseline on the range from 1/2 to one. -/
theorem large_baseline (r : Mesh (1/2) 1) (hr : r.Cut z) (hz : 1/2 ≤ z) (hz' : z ≤ 1) :
    r.eval (fun x => min x z - (1-x)) = 1/4 - (1-z)^2/2 := by
  have h := r.hinge hr
  rw [max_eq_left (sub_nonneg.mpr hz), max_eq_right (sub_nonpos.mpr hz')] at h
  have he : r.eval (fun x => min x z - (1-x)) + r.eval (fun x => max (z-x) 0)
      = r.eval (fun x => 1*x + (z-1)) := by
    rw [← r.add]
    apply congrArg r.eval
    funext x
    dsimp only
    rcases le_total x z with hx | hx
    · rw [min_eq_left hx, max_eq_left (sub_nonneg.mpr hx)]
      ring
    · rw [min_eq_right hx, max_eq_right (sub_nonpos.mpr hx)]
      ring
  linarith only [h, he, r.affine 1 (z-1)]

/-- The three positive ranges give at least one quarter plus the
surplus W, less the clipped loss. Only the last partition must resolve
an additional breakpoint, at z. -/
theorem positive_sum (l : Mesh 0 (1-z)) (m : Mesh (1-z) (1/2)) (r : Mesh (1/2) 1)
    (hr : r.Cut z) (g D : ℝ → ℝ)
    (hD : ∀ x, 0 < x → x < 1/2 → 0 ≤ D x)
    (hpos : ∀ x, 0 < x → x < 1/2 → 1-x ≤ g x + 2*D x)
    (hU : ∀ x, 0 < x → x < 1-z → 1-2*x-U ≤ 2*D x)
    (hzero : ∀ x, 1/2 < x → x < 1 → D x = 0)
    (hg : ∀ x, 1/2 < x → x < 1 → x ≤ g x) :
    let E := fun x => rowExcess z (g x) (1-x) (D x)
    let W := fun x => rowSurplus z (g x) x
    1/4 + (m.eval W + r.eval W) - l.eval (fun x => rowLoss z (g x) U x)
      ≤ l.eval E + m.eval E + r.eval E := by
  intro E W
  let k := fun x => rowLoss z (g x) U x
  have hz : 1/2 ≤ z := by linarith only [m.ordered]
  have hz' : z ≤ 1 := by linarith only [l.ordered]
  have hl : l.eval (fun x => max (1-z-x) 0) ≤ l.eval E + l.eval k := by
    rw [← l.add]
    apply l.mono
    intro x h₁ h₂
    rw [max_eq_left (sub_nonneg.mpr h₂.le)]
    have h₃ := h₂.trans_le m.ordered
    exact sub_le_iff_le_add.mp
      (positive_row_small h₂.le (hD x h₁ h₃) (hpos x h₁ h₃) (hU x h₁ h₂))
  rw [l.hinge (l.cut_right le_rfl), sub_zero, max_eq_left l.ordered, sub_self,
    max_self] at hl
  have hm : m.eval W ≤ m.eval E := by
    apply m.mono
    intro x h₁ h₂
    have h₃ := l.ordered.trans_lt h₁
    exact positive_row_middle h₁.le h₂.le (hD x h₃ h₂) (hpos x h₃ h₂)
  have hb : r.eval (fun x => min x z - (1-x)) + r.eval W ≤ r.eval E := by
    rw [← r.add]
    apply r.mono
    intro x h₁ h₂
    dsimp only [E, W]
    rw [hzero x h₁ h₂]
    exact (positive_row_large hz h₁.le (hg x h₁ h₂)).ge
  rw [large_baseline r hr hz hz'] at hb
  unfold k at hl
  linarith only [hl, hm, hb]

/-- The width available to the clipped horizontal losses sums to at
most the quadratic loss bound. The variable v is U-t. -/
theorem loss_sum_le (q : Mesh 0 (U-(2*z-1))) (hz : z ≤ 1) (hU : U ≤ 1)
    (hk : q.Cut (U-z)) (h : ℝ → ℝ) :
    q.eval (fun v => max (min (h (U-v)) ((1+(U-v))/2) - max z (U-v)) 0)
      ≤ loss z (U-(2*z-1)) := by
  rw [← loss_sum q hz hk]
  apply q.mono
  intro v hv hv'
  exact max_le (sub_le_sub_right (min_le_right _ _) _)
    (sub_nonneg.mpr (max_le (by linarith) (by linarith)))

/-- Front rows pay the baseline and retain a surplus for the back rows.
M can be replaced by 3z-1 if the true boundary is any larger. -/
theorem front_sum_split (q : Mesh 0 (2*z-1)) (hM : M ≤ 3*z-1)
    (ha : q.Cut (2*(M-1/2)/3)) (hb : q.Cut (M-z))
    (P Q E : ℝ → ℝ)
    (hP : ∀ t, 0 < t → t < 2*z-1 → min z (M-t) ≤ P t)
    (hE : ∀ t, 0 < t → t < 2*z-1 → max (P t - Q t) 0 ≤ E t) :
    B z (M-(2*z-1)) + q.eval (fun t => max (P t - max (M-t) ((1+t)/2)) 0) ≤
      q.eval E + q.eval (fun t => max (Q t - (1+t)/2) 0) := by
  rw [← le_sub_iff_add_le, ← q.add, ← q.sub]
  apply front_sum q hM ha hb
  intro t h₁ h₂
  exact le_sub_iff_add_le.mpr (front_row (hP t h₁ h₂) (hE t h₁ h₂))

end OrdinalMST.Balance
end
