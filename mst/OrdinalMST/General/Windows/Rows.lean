import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Pointwise estimates for the first rows of the deferred area argument

All coordinates are in the normalization where the threshold is one.
The statements compare real slice lengths, without any assumption of
differentiability or continuity. They are independent of the later
integral comparisons.
-/

noncomputable section
namespace OrdinalMST.Balance

/-- Vertical length g and horizontal length h clipped to the band z.
D is the length of the empty-window slice. -/
def rowExcess (z g h D : ℝ) : ℝ := min g z + 2*D - min h z

/-- Density of the loss on the first interval of positive rows. -/
def rowLoss (z g U x : ℝ) : ℝ :=
  min (1-z-x) (min (max (g-z) 0) (max (U+x-z) 0))

/-- Density of the surplus W on the other two intervals. -/
def rowSurplus (z g x : ℝ) : ℝ :=
  max (min g z - max x (1-x)) 0

variable {z g h D U x y c t : ℝ}

/-- The clipped row inequality follows from an unclipped bound on
the horizontal contribution and nonnegativity of D. -/
theorem row_basic (hD : 0 ≤ D) (hbound : min h z ≤ g + 2*D) :
    max (min g z - min h z) 0 ≤ rowExcess z g h D := by
  unfold rowExcess
  refine max_le (by linarith only [hD]) ?_
  rcases le_total g z with hl | hl
  · rw [min_eq_left hl]
    linarith only [hbound]
  · rw [min_eq_right hl]
    linarith only [hD, min_le_right h z]

/-- When a first site exists, its threshold either bounds the row
without being raised or forces a large enough width. -/
theorem row_with_site (hD : 0 ≤ D) (henv : min c z ≤ g + D)
    (hsite : h ≤ c + D ∨ 2*(z-c) ≤ D) :
    max (min g z - min h z) 0 ≤ rowExcess z g h D := by
  apply row_basic hD
  rcases le_total c z with hcz | hcz
  · rw [min_eq_left hcz] at henv
    rcases hsite with he | he
    · linarith only [henv, he, min_le_left h z]
    · linarith only [henv, he, hD, min_le_right h z]
  · rw [min_eq_right hcz] at henv
    linarith only [henv, hD, min_le_right h z]

/-- When there is no first site, the interval up to 1/2 is empty. -/
theorem row_without_site (hg : y ≤ g) (hh : h ≤ 1-y) :
    max (min g z - min h z) 0 ≤ rowExcess z g h (max (1/2-y) 0) := by
  apply row_basic (le_max_right _ _)
  linarith only [hh, hg, le_max_left (1/2-y) (0 : ℝ), min_le_left h z]

/-- First range, x ≤ 1-z. Here the horizontal slice contributes z.
The third loss cutoff uses the first positive site's right endpoint. -/
theorem positive_row_small (hx : x ≤ 1-z) (hD : 0 ≤ D)
    (hpos : 1-x ≤ g + 2*D) (hU : 1-2*x-U ≤ 2*D) :
    1-z-x - rowLoss z g U x ≤ rowExcess z g (1-x) D := by
  unfold rowExcess rowLoss
  rw [min_eq_right (show z ≤ 1-x by linarith)]
  have hl : 1-z-x - (min g z + 2*D - z) ≤
      min (1-z-x) (min (max (g-z) 0) (max (U+x-z) 0)) := by
    rcases le_total g z with hc | hc
    · rw [min_eq_left hc]
      exact le_min (by linarith) (le_min (by linarith [le_max_right (g-z) (0 : ℝ)])
        (by linarith [le_max_right (U+x-z) (0 : ℝ)]))
    · rw [min_eq_right hc]
      exact le_min (by linarith) (le_min (by linarith [le_max_left (g-z) (0 : ℝ)])
        (by linarith [le_max_left (U+x-z) (0 : ℝ)]))
  linarith only [hl]

/-- Middle range, 1-z ≤ x ≤ 1/2. The excess pays the full surplus. -/
theorem positive_row_middle (hl : 1-z ≤ x) (hr : x ≤ 1/2) (hD : 0 ≤ D)
    (hpos : 1-x ≤ g + 2*D) :
    rowSurplus z g x ≤ rowExcess z g (1-x) D := by
  unfold rowSurplus
  rw [max_eq_right (show x ≤ 1-x by linarith)]
  have he := row_basic (z := z) (h := 1-x) hD ((min_le_left _ _).trans hpos)
  rw [min_eq_left (show 1-x ≤ z by linarith)] at he
  exact he

/-- Last range, 1/2 ≤ x. The empty-window term vanishes and the
baseline contribution can be separated from the surplus exactly. -/
theorem positive_row_large (hz : 1/2 ≤ z) (hx : 1/2 ≤ x) (hg : x ≤ g) :
    rowExcess z g (1-x) 0 = min x z - (1-x) + rowSurplus z g x := by
  unfold rowExcess rowSurplus
  rw [min_eq_left (show 1-x ≤ z by linarith), max_eq_left (show 1-x ≤ x by linarith)]
  rcases le_total x z with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr (le_min hg h))]
    linarith
  · rw [min_eq_right h, min_eq_right (h.trans hg), max_eq_right (sub_nonpos.mpr h)]
    linarith

/-- The three loss cutoffs are the vertical slice of the region
z < x+t < 1-x, x+t < g(x), t < U. -/
theorem loss_slice (hband : z < x+t) :
    x+t-z < rowLoss z g U x ↔ x+t < 1-x ∧ x+t < g ∧ t < U := by
  unfold rowLoss
  have hn := not_lt_of_ge (sub_nonneg.mpr hband.le)
  rw [lt_min_iff, lt_min_iff, lt_max_iff, lt_max_iff, or_iff_left hn, or_iff_left hn]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A boundary at or below 2z-1 eliminates the entire loss. -/
theorem no_row_loss (hx : x ≤ 1-z) (hU : U ≤ 2*z-1) :
    rowLoss z g U x = 0 := by
  unfold rowLoss
  rw [max_eq_right (show U+x-z ≤ 0 by linarith),
    min_eq_right (le_max_right _ _), min_eq_right (sub_nonneg.mpr hx)]

/-- The width in t available to the truncated rows that cross the
line x = (1-t)/2 equals the positive-row surplus. -/
theorem surplus_width (z g x : ℝ) :
    max (min g z - x - max 0 (1-2*x)) 0 = rowSurplus z g x := by
  unfold rowSurplus
  rcases le_total x (1-x) with h | h
  · rw [max_eq_right h, max_eq_right (show 0 ≤ 1-2*x by linarith)]
    congr 1
    linarith
  · rw [max_eq_left h, max_eq_left (show 1-2*x ≤ 0 by linarith)]
    rw [sub_zero]

/-- Every point of the truncated row beyond R₀(t) lies in that width. -/
theorem surplus_point (ht : 0 < t) (hb : t < 2*z-1)
    (hx : (1-t)/2 < x) (hp : x+t < min g z) :
    1-z < x ∧ max 0 (1-2*x) < t ∧ t < min g z - x := by
  exact ⟨by linarith, max_lt ht (by linarith), by linarith⟩

/-- The clipped horizontal loss on row -t is dominated by the
uncut triangle minus the part beyond the diagonal. -/
theorem loss_row_bound (h : ℝ) (ht : 2*z-1 ≤ t) (hi : t ≤ 1) :
    max (min h ((1+t)/2) - max z t) 0 ≤ (t-(2*z-1))/2 - max (t-z) 0 := by
  rcases le_total t z with htz | htz
  · rw [max_eq_left htz, max_eq_right (sub_nonpos.mpr htz)]
    exact max_le (by linarith [min_le_right h ((1+t)/2)]) (by linarith)
  · rw [max_eq_right htz, max_eq_left (sub_nonneg.mpr htz)]
    exact max_le (by linarith [min_le_right h ((1+t)/2)]) (by linarith)

/-- Split the front contribution into the baseline integrated by
front_sum and the additional W₂ available to the back rows.
P and Q denote the clipped slice lengths at -t. -/
theorem front_row {M P Q E : ℝ} (hP : min z (M-t) ≤ P) (hE : max (P-Q) 0 ≤ E) :
    max (min z (M-t) - (1+t)/2) 0 + max (P - max (M-t) ((1+t)/2)) 0 ≤
      E + max (Q - (1+t)/2) 0 := by
  have hbase : max (P - (1+t)/2) 0 ≤ E + max (Q - (1+t)/2) 0 :=
    max_le (by linarith only [(le_max_left _ _).trans hE, le_max_left (Q - (1+t)/2) 0])
      (add_nonneg ((le_max_right _ _).trans hE) (le_max_right _ _))
  apply le_trans _ hbase
  rcases le_total (M-t) ((1+t)/2) with h | h
  · rw [max_eq_right h,
      max_eq_right (sub_nonpos.mpr ((min_le_right z (M-t)).trans h)), zero_add]
  · rw [max_eq_left h]
    rcases le_total P (M-t) with hp | hp
    · rw [max_eq_right (sub_nonpos.mpr hp), add_zero]
      exact max_le_max (sub_le_sub_right hP _) le_rfl
    · rw [max_eq_left (sub_nonneg.mpr hp)]
      rcases le_total (min z (M-t)) ((1+t)/2) with hm | hm
      · rw [max_eq_right (sub_nonpos.mpr hm)]
        linarith only [h, le_max_left (P - (1+t)/2) 0]
      · rw [max_eq_left (sub_nonneg.mpr hm)]
        linarith only [min_le_right z (M-t), le_max_left (P - (1+t)/2) 0]

end OrdinalMST.Balance
end
