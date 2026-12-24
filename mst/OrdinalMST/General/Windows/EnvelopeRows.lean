import OrdinalMST.General.Windows.Envelope
import OrdinalMST.General.Windows.Middle

/-!
# Empty-window slices for the normalized arm

The first interval to the right of a row supplies its empty-window depth.
This file connects that finite definition and the suprema defining the
envelope with the pointwise inequalities used in the three-range balance.
-/

noncomputable section
namespace OrdinalMST.Window.Arm

open Classical

variable {V : Type*} [PseudoMetricSpace V]

def ahead (a : Arm V) (y : ℝ) : Finset ℕ :=
  (Finset.range (a.n + 1)).filter fun i => a.Keep i ∧ y < a.l i

/-- The empty-window depth D(y), with the 1/2 cutoff. -/
def depth (a : Arm V) (y : ℝ) : ℝ :=
  if h : (a.ahead y).Nonempty then a.r ((a.ahead y).min' h) - y
  else max (1/2-y) 0

/-- Vertical slice length and the negative of the right boundary at -U. -/
def vert (a : Arm V) (z U y : ℝ) : ℝ := y - a.env z U y

def farBoundary (a : Arm V) (z U : ℝ) : ℝ :=
  -sSup (a.positions z U (· ≤ -U))

variable {a : Arm V} {z U y t : ℝ} {i j : ℕ}

theorem ahead_iff : i ∈ a.ahead y ↔ a.Keep i ∧ y < a.l i := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, ?_⟩
  exact fun h => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h.1.1), h⟩

theorem first_right (h : (a.ahead y).Nonempty) :
    ∃ j, a.Keep j ∧ y < a.l j ∧ a.depth y = a.r j - y ∧
      ∀ i, a.Keep i → y < a.l i → j ≤ i := by
  have hmem := ahead_iff.mp ((a.ahead y).min'_mem h)
  refine ⟨_, hmem.1, hmem.2, ?_, fun i hi hy =>
    (a.ahead y).min'_le i (ahead_iff.mpr ⟨hi, hy⟩)⟩
  rw [depth, dif_pos h]

theorem depth_nonneg (a : Arm V) (y : ℝ) : 0 ≤ a.depth y := by
  by_cases h : (a.ahead y).Nonempty
  · obtain ⟨j, hj, hleft, hD, _⟩ := first_right h
    rw [hD]
    exact sub_nonneg.mpr (hleft.le.trans (a.ord.valid _ hj.1))
  · rw [depth, dif_neg h]
    exact le_max_right _ _

theorem depth_zero (a : Arm V) (hy : 1/2 ≤ y) : a.depth y = 0 := by
  have hempty : ¬(a.ahead y).Nonempty := by
    rintro ⟨j, hj⟩
    obtain ⟨hkeep, hl⟩ := ahead_iff.mp hj
    linarith only [hy, hkeep.2, hl, a.ord.valid _ hkeep.1]
  rw [depth, dif_neg hempty, max_eq_right (sub_nonpos.mpr hy)]

theorem vert_ge (a : Arm V) (z U : ℝ) (hy : y ≤ 1) : y ≤ a.vert z U y := by
  unfold vert
  linarith only [a.env_le_zero z U hy]

/-- Basic row estimate, including rows without a first interval. -/
theorem row_bound (a : Arm V) (U : ℝ) (hz : z ≤ 713/1000) (hy : y ≤ 1) :
    min (a.horiz z U y) z ≤ a.vert z U y + 2*a.depth y := by
  by_cases h : (a.ahead y).Nonempty
  · obtain ⟨j, hj, hl, hD, _⟩ := first_right h
    have henv := (envelope (U := U) hj hz hl.le).1
    have hsite := row_site (U := U) hj hz hl
    have hnn := a.depth_nonneg y
    rw [hD] at hnn ⊢
    unfold vert
    rcases le_total (a.c (a.site j)) z with hcz | hcz
    · rw [min_eq_left hcz] at henv
      rcases hsite with h₁ | h₁
      · linarith only [henv, h₁, min_le_left (a.horiz z U y) z]
      · linarith only [henv, h₁, hnn, min_le_right (a.horiz z U y) z]
    · rw [min_eq_right hcz] at henv
      linarith only [henv, hnn, min_le_right (a.horiz z U y) z]
  · rw [depth, dif_neg h]
    linarith only [a.horiz_le z U hy, a.vert_ge z U hy, le_max_left (1/2-y) (0 : ℝ),
      min_le_left (a.horiz z U y) z]

theorem row_excess (a : Arm V) (U : ℝ) (hz : z ≤ 713/1000) (hy : y ≤ 1) :
    max (min (a.vert z U y) z - min (a.horiz z U y) z) 0 ≤
      Balance.rowExcess z (a.vert z U y) (a.horiz z U y) (a.depth y) :=
  Balance.row_basic (a.depth_nonneg y) (a.row_bound U hz hy)

/-- Stronger estimate for positive rows. -/
theorem positive_row (a : Arm V) (U : ℝ) (hz : z ≤ 713/1000)
    (hy : 0 < y) (hy1 : y ≤ 1) :
    1-y ≤ a.vert z U y + 2*a.depth y := by
  by_cases h : (a.ahead y).Nonempty
  · obtain ⟨j, hj, hl, hD, _⟩ := first_right h
    have henv := (envelope (U := U) hj hz hl.le).2.2 (hy.trans hl)
    rw [hD]
    unfold vert
    linarith only [henv]
  · rw [depth, dif_neg h]
    linarith only [a.vert_ge z U hy1, le_max_left (1/2-y) (0 : ℝ)]

/-- The first positive interval supplies the additional floor on D. -/
theorem positive_floor (hi : a.Keep i) (hU : U = 1 - 2*a.r i)
    (hfirst : ∀ j, a.Keep j → 0 < a.l j → i ≤ j) (hy : 0 < y) :
    1-2*y-U ≤ 2*a.depth y := by
  by_cases h : (a.ahead y).Nonempty
  · obtain ⟨j, hj, hl, hD, _⟩ := first_right h
    have hrij := a.ord.right i j (hfirst j hj (hy.trans hl)) hj.1
    linarith only [hrij, hD, hU]
  · rw [depth, dif_neg h]
    linarith only [hi.2, hU, le_max_left (1/2-y) (0 : ℝ)]

/-- All the middle-row hypotheses follow from the arm itself. The
witness is the capped label of the first site to the right of -t. -/
theorem middle_row (hi : a.Keep i) (hpos : 0 < a.l i) (hU : U = 1 - 2*a.r i)
    (hM : a.boundary (713/1000) U < (1+U)/2) (hz : z ≤ 713/1000)
    (ht : 0 < t) (htu : t < U) :
    Balance.MiddleRow z U (a.boundary z U) (a.farBoundary z U) t
      (a.vert z U (-t)) (a.horiz z U (-t)) (a.depth (-t)) := by
  refine ⟨a.depth_nonneg _, a.row_bound U hz (by linarith only [ht]),
    reaches hi hpos hU hz ht htu, ?_, ?_⟩
  · have h : sSup (a.positions z U (· ≤ -U)) ≤ a.env z U (-t) :=
      threshold_mono le_rfl (fun _ hx => hx.trans_lt (neg_lt_neg htu))
    unfold vert farBoundary
    linarith only [h]
  · have hli : -t < a.l i := by linarith only [hpos, ht]
    have ha : (a.ahead (-t)).Nonempty := ⟨i, ahead_iff.mpr ⟨hi, hli⟩⟩
    obtain ⟨j, hj, hl, hD, hfirst⟩ := first_right ha
    have hen := envelope (U := U) hj hz hl.le
    have hbridge := bridge hi hpos hU hM hz (hfirst i hi hli) ((neg_lt_neg htu).trans hl)
    have ho : a.o ≤ -t := by
      obtain ⟨h₁, h₂⟩ := boundary_bounds hi hpos hU hz
      linarith only [h₁, h₂, htu]
    have alt := middle_alternatives hj hz hl htu ho
    refine ⟨a.c (a.site j), ?_, ?_, ?_, ?_⟩
    · unfold vert
      linarith only [hen.1, hD]
    · rw [show a.depth (-t) - t = a.r j by linarith only [hD]]
      unfold vert
      linarith only [hen.2.1, hD]
    · linarith only [hbridge, hD]
    · rwa [show a.depth (-t) = a.r j + t by linarith only [hD]]

open Balance

/-- The three positive ranges for this particular arm. -/
theorem positive_total (hi : a.Keep i) (hU : U = 1 - 2*a.r i)
    (hfirst : ∀ j, a.Keep j → 0 < a.l j → i ≤ j) (hz : z ≤ 713/1000)
    (l : Mesh 0 (1-z)) (m : Mesh (1-z) (1/2)) (r : Mesh (1/2) 1) (hr : r.Cut z) :
    let E := fun x => rowExcess z (a.vert z U x) (1-x) (a.depth x)
    let W := fun x => rowSurplus z (a.vert z U x) x
    1/4 + (m.eval W + r.eval W) - l.eval (fun x => rowLoss z (a.vert z U x) U x)
      ≤ l.eval E + m.eval E + r.eval E := by
  exact positive_sum l m r hr (a.vert z U) a.depth
    (fun x _ _ => a.depth_nonneg x)
    (fun _ h₁ h₂ => a.positive_row U hz h₁ (by linarith only [h₂]))
    (fun _ hx _ => positive_floor hi hU hfirst hx)
    (fun _ hx _ => a.depth_zero hx.le) (fun _ _ hx => a.vert_ge z U hx.le)

/-- Vertical slice length on a negative row, truncated to z. -/
def P (a : Arm V) (z U t : ℝ) : ℝ := min (a.vert z U (-t)) z

/-- Horizontal slice length on a negative row, truncated to z. -/
def Q (a : Arm V) (z U t : ℝ) : ℝ := min (a.horiz z U (-t)) z

def negativeExcess (a : Arm V) (z U t : ℝ) : ℝ :=
  rowExcess z (a.vert z U (-t)) (a.horiz z U (-t)) (a.depth (-t))

theorem front_total (a : Arm V) (U : ℝ) (hz : z ≤ 713/1000)
    {M : ℝ} (hbound : M ≤ a.boundary z U)
    (q : Mesh 0 (2*z-1)) (hM : M ≤ 3*z-1)
    (ha : q.Cut (2*(M-1/2)/3)) (hb : q.Cut (M-z)) :
    B z (M-(2*z-1)) + q.eval (fun t => max (a.P z U t - max (M-t) ((1+t)/2)) 0) ≤
      q.eval (a.negativeExcess z U) + q.eval (fun t => max (a.Q z U t - (1+t)/2) 0) := by
  apply front_sum_split q hM ha hb (a.P z U) (a.Q z U) (a.negativeExcess z U)
  · intro t ht _
    have h : a.env z U (-t) ≤ -a.boundary z U := by
      rw [boundary, neg_neg]
      exact threshold_mono le_rfl (fun _ hx => hx.le.trans (by linarith only [ht]))
    unfold P vert
    exact le_min ((min_le_right _ _).trans (by linarith only [h, hbound])) (min_le_left _ _)
  · intro t ht _
    exact a.row_excess U hz (by linarith only [ht] : -t ≤ 1)

theorem middle_total (hi : a.Keep i) (hpos : 0 < a.l i) (hU : U = 1 - 2*a.r i)
    (hM : a.boundary (713/1000) U < (1+U)/2) (hz : z ≤ 713/1000) (hz' : 1/2 ≤ z)
    {M N : ℝ} (hm : M = a.boundary z U) (hn : N = a.farBoundary z U)
    (q : Mesh 0 (U-(2*z-1))) (hk : q.Cut (U-z)) (cuts : MiddleCuts q (M-U) (U+z-N)) :
    J (U-(2*z-1)) (M-U) (U+z-N) ≤
      q.eval (fun v => a.negativeExcess z U (U-v)) +
      loss z (U-(2*z-1)) - q.eval (fun v => lost z (U-v) (a.horiz z U (-(U-v)))) := by
  subst M N
  exact Balance.middle_total q (by linarith only [hz]) (by linarith only [hU, hi.2])
    (by linarith only [hU, hpos, a.ord.valid _ hi.1]) (boundary_bounds hi hpos hU hz).1 hk cuts
    (fun t => a.vert z U (-t)) (fun t => a.horiz z U (-t)) (fun t => a.depth (-t))
    (fun _ ht htu => middle_row hi hpos hU hM hz (by linarith only [hz', ht]) htu)

theorem back_total (a : Arm V) (hz : z ≤ 713/1000) {M N : ℝ}
    (hm : U ≤ M) (hu : 0 ≤ U) (hn : N = a.farBoundary z U)
    (q : Mesh 0 (3*z-1-M)) (cuts : BackCuts q (M-U) (U+z-N)) :
    Balance.V (3*z-1-M) (M-U) (U+z-N) ≤
      q.eval (fun w => a.negativeExcess z U (M+w)) +
      q.eval (fun w => max (a.Q z U (M+w)-(1+(M+w))/3) 0) := by
  apply Balance.back_total q cuts (a.P z U) (a.Q z U) (a.negativeExcess z U)
  · intro t ht _
    have h : a.env z U (-t) ≤ -a.farBoundary z U := by
      rw [farBoundary, neg_neg]
      exact threshold_mono le_rfl (fun _ hx => hx.le.trans (by linarith only [ht, hm]))
    unfold P vert
    exact le_min ((min_le_right _ _).trans (by linarith only [h, hn])) (min_le_left _ _)
  · intro t ht _
    exact a.row_excess U hz (by linarith only [ht, hm, hu] : -t ≤ 1)

end OrdinalMST.Window.Arm
