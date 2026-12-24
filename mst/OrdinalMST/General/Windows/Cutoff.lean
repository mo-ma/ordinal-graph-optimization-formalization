import OrdinalMST.General.Windows.Balance

/-!
# First cutoff for the deferred area estimate

The first pass uses z = 713/1000. If the boundary M is far enough
to the left, the front-row contribution alone pays the entire loss.
The polynomial proof keeps an explicit positive margin in both cases.
-/

noncomputable section
namespace OrdinalMST.Balance

/-- Uniform bound on the lost area at either cutoff. -/
theorem loss_le_half (z : ℝ) {T : ℝ} (hT : 0 ≤ T) : loss z T ≤ (1-z)^2/2 := by
  unfold loss
  rcases le_total T (1-z) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hT (hT.trans h)), sq_nonneg T]
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [sq_nonneg (2*(1-z)-T)]

/-- When the whole front range saturates, its contribution covers the
loss for both choices of z. -/
theorem full_front {z T : ℝ} (hz : 1/2 ≤ z^2) (hT : 0 ≤ T) :
    loss z T ≤ (2*z-1)^2/4 := by
  linarith only [loss_le_half z hT, hz]

/-- The first cutoff with a uniform margin of 0.0003203.
Here T = U - (2z-1), X = M - (2z-1). -/
theorem first_cutoff_margin {X T : ℝ} (hT : 0 ≤ T) (hX : X ≤ 713/1000)
    (hM : 1 - 713/1000 + T/2 ≤ X) :
    loss (713/1000) T + 3203/10000000 ≤ B (713/1000) X := by
  have hs : (713/1000 - X)^2 ≤ (426/1000 - T/2)^2 := by
    have h₁ : 0 ≤ 426/1000 - T/2 - (713/1000 - X) := by linarith
    have h₂ : 0 ≤ 426/1000 - T/2 + (713/1000 - X) := by linarith
    linarith only [mul_nonneg h₁ h₂]
  have hb : B (713/1000) X = (426/1000)^2/4 - (713/1000-X)^2/6 := by
    unfold B
    rw [max_eq_left (show 0 ≤ X - (3/2 - 2*(713/1000)) by linarith),
      max_eq_left (show 0 ≤ X - (1 - 713/1000) by linarith)]
    ring
  rw [hb]
  unfold loss
  rcases le_total T (287/1000) with h | h
  · -- The quadratic difference is concave on the first interval.
    rw [max_eq_right (show T - (1-713/1000) ≤ 0 by linarith)]
    linarith only [hs, hT, h, mul_nonneg hT (sub_nonneg.mpr h)]
  · -- On the second interval complete the square in 2(1-z)-T.
    rw [max_eq_left (show 0 ≤ T - (1-713/1000) by linarith)]
    linarith only [hs, sq_nonneg ((574/1000-T) - 556/10000)]

theorem first_cutoff {X T : ℝ} (hT : 0 ≤ T) (hX : X ≤ 713/1000)
    (hM : 1 - 713/1000 + T/2 ≤ X) :
    loss (713/1000) T ≤ B (713/1000) X := by
  linarith only [first_cutoff_margin hT hX hM]

/-- The same cutoff expressed directly in terms of the two boundary positions. -/
theorem first_cutoff_M {M U : ℝ} (hU : 2*(713/1000)-1 ≤ U)
    (hM : M ≤ 3*(713/1000)-1) (h : (1+U)/2 ≤ M) :
    loss (713/1000) (U - (2*(713/1000)-1)) ≤ B (713/1000) (M - (2*(713/1000)-1)) := by
  apply first_cutoff <;> linarith

end OrdinalMST.Balance
end
