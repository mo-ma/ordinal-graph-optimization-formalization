import OrdinalMST.General.Windows.Envelope
import OrdinalMST.General.Windows.Rows

/-!
# Transferring points between slices of the envelope

The horizontal length is defined by a supremum. A point strictly inside
that span satisfies the vertical test. Conversely a point passing the
vertical test lies at most at the horizontal endpoint. The distinction
matters on the edges of the regions used in the area comparison.
-/

noncomputable section
namespace OrdinalMST.Window.Arm
open OrdinalMST.Balance

variable {V : Type*} [PseudoMetricSpace V]
variable {a : Arm V} {z U x y t u : ℝ}

/-- Horizontal interior points give a strict vertical inequality. -/
theorem horiz_to_env (hxy : y < x) (hh : x-y < a.horiz z U y) : a.env z U x < y := by
  by_contra! hb
  have hr : sSup (a.row z U y) ≤ x := by
    apply csSup_le (show (a.row z U y).Nonempty from ⟨y, Or.inl rfl⟩)
    rintro s (rfl | ⟨_, _, hs⟩)
    · exact hxy.le
    · by_contra! h
      exact (not_le_of_gt hs) (hb.trans (a.env_mono z U h.le))
  unfold horiz at hh
  linarith only [hh, hr]

/-- The reverse direction admits an endpoint. -/
theorem env_to_horiz (hxy : y < x) (hx : x ≤ 1) (he : a.env z U x < y) :
    x-y ≤ a.horiz z U y :=
  sub_le_sub_right (le_csSup (a.row_bdd z U y) (Or.inr ⟨hxy, hx, he⟩)) _

/-- To the right of zero the closed boundary test supplies a lower
bound for the vertical envelope. -/
theorem env_from_boundary (a : Arm V) (z U : ℝ) (hx : 0 < x) :
    -a.boundary z U ≤ a.env z U x := by
  rw [boundary, neg_neg]
  exact threshold_mono le_rfl (fun _ hp => hp.trans_lt hx)

/-- Beyond the boundary a negative row cannot reach a positive abscissa. -/
theorem back_stops (hu : 0 ≤ u) (hm : a.boundary z U < u) :
    a.horiz z U (-u) ≤ u := by
  have hr : sSup (a.row z U (-u)) ≤ 0 := by
    apply csSup_le (show (a.row z U (-u)).Nonempty from ⟨-u, Or.inl rfl⟩)
    rintro s (he | ⟨_, _, hs⟩)
    · rw [he]
      linarith
    · by_contra! h
      linarith only [a.env_from_boundary z U h, hm, hs]
  unfold horiz
  linarith only [hr]

/-- A point of the front row beyond (1+t)/2 consumes only the width
allocated to the positive-row surplus W. -/
theorem front_to_positive (ht : 0 < t) (hb : t < 2*z-1) (hstart : (1+t)/2 < x+t)
    (hend : x+t < min (a.horiz z U (-t)) z) :
    1-z < x ∧ max 0 (1-2*x) < t ∧ t < min (x - a.env z U x) z - x := by
  obtain ⟨hh, hz⟩ := lt_min_iff.mp hend
  have he : a.env z U x < -t := horiz_to_env (by linarith) (by linarith)
  exact surplus_point ht hb (by linarith) (lt_min (by linarith) hz)

/-- Transfer a back row at -u to the front column -t. The last two
inequalities delimit precisely the width used by the surplus W₂. -/
theorem back_to_front (hu : 0 ≤ u) (hm : a.boundary z U < u)
    (hstart : (1+u)/3 < u-t) (hend : u-t < min (a.horiz z U (-u)) z) :
    0 < t ∧ t < 2*z-1 ∧ max (a.boundary z U-t) ((1+t)/2) < u-t ∧
      u-t < min (-t - a.env z U (-t)) z := by
  obtain ⟨hh, hb⟩ := lt_min_iff.mp hend
  have hs := back_stops hu hm
  have he : a.env z U (-t) < -u := horiz_to_env (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, max_lt (by linarith) (by linarith),
    lt_min (by linarith) hb⟩

/-- Loss counted vertically on a positive column maps to the horizontal
interval in the middle rows, possibly at its right endpoint. -/
theorem loss_to_middle (hz : 0 ≤ z) (hx : 0 < x) (hband : z < x+t)
    (hl : x+t-z < rowLoss z (x - a.env z U x) U x) :
    2*z-1 < t ∧ t < U ∧ max z t < x+t ∧ x+t ≤ min (a.horiz z U (-t)) ((1+t)/2) := by
  obtain ⟨ha, hb, hc⟩ := (loss_slice hband).mp hl
  have hh : x - (-t) ≤ a.horiz z U (-t) := env_to_horiz (by linarith)
    (by linarith) (by linarith)
  exact ⟨by linarith, hc, max_lt hband (by linarith), le_min (by linarith) (by linarith)⟩

/-- Conversely, the interior of the horizontal interval satisfies
all three strict vertical loss tests. -/
theorem middle_to_loss (hz : 0 ≤ z) (hu : t < U) (hstart : max z t < x+t)
    (hend : x+t < min (a.horiz z U (-t)) ((1+t)/2)) :
    0 < x ∧ x < 1-z ∧ 0 < x+t-z ∧ x+t-z < rowLoss z (x - a.env z U x) U x := by
  obtain ⟨hband, ht⟩ := max_lt_iff.mp hstart
  obtain ⟨hh, hr⟩ := lt_min_iff.mp hend
  have he : a.env z U x < -t := horiz_to_env (by linarith) (by linarith)
  exact ⟨by linarith, by linarith, sub_pos.mpr hband,
    (loss_slice hband).mpr ⟨by linarith, by linarith, hu⟩⟩

end OrdinalMST.Window.Arm
end
