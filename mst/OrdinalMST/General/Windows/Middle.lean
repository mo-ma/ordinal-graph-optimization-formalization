import OrdinalMST.General.Windows.RowTotals

/-!
# Negative rows away from the origin

The comparison on each middle row needs one site. Its right endpoint is
D − t and its capped label is c. The three alternatives describe the
large-label, unraised-threshold, and raised-threshold cases.
-/

noncomputable section
namespace OrdinalMST.Balance

/-- Geometric data used on the horizontal slice at −t. -/
structure MiddleRow (z U M N t g h D : ℝ) : Prop where
  nonneg : 0 ≤ D
  basic : min h z ≤ g+2*D
  reaches : t ≤ h
  left : g ≤ N-t
  witness : ∃ c, min c z ≤ g+D ∧ min c (1-(D-t)) ≤ g+D ∧
    (1+U)/2-M ≤ D-t+c ∧
    (z ≤ c ∨ h ≤ D+c ∨ h ≤ (1+t)/2-2*(z-c))

/-- The part of the loss belonging to the horizontal row −t. -/
def lost (z t h : ℝ) : ℝ := max (min h ((1+t)/2) - max z t) 0

/-- The normalized integrand denoted by Y(t) in the paper. -/
def middleY (z t g h D : ℝ) : ℝ :=
  rowExcess z g h D + ((1+t)/2 - max z t) - lost z t h

variable {z U M N t g h D : ℝ}

private lemma row_slack (ht : 2*z-1 ≤ t) (hu : t ≤ 1) :
    0 ≤ (1+t)/2 - max z t - lost z t h := by
  have hh : max z t ≤ (1+t)/2 := max_le (by linarith) (by linarith)
  apply sub_nonneg.mpr
  exact max_le (by linarith only [min_le_right h ((1+t)/2)]) (sub_nonneg.mpr hh)

private lemma row_cut (ht : 2*z-1 ≤ t) (hu : t ≤ 1) (hr : t ≤ h) (hz : z ≤ h) :
    h - z + ((1+t)/2-max z t) - lost z t h ≥ (1+t)/2-z := by
  unfold lost
  have hh : max z t ≤ min h ((1+t)/2) :=
    le_min (max_le hz hr) (max_le (by linarith) (by linarith))
  rw [max_eq_left (sub_nonneg.mpr hh)]
  linarith only [min_le_left h ((1+t)/2)]

/-- The first pointwise comparison controls the deficit below the cutoff.
When a threshold was raised, its width term pays for the deficit. -/
theorem MiddleRow.first (a : MiddleRow z U M N t g h D) (ht : 2*z-1 ≤ t) (hu : t ≤ 1) :
    min ((t-(2*z-1))/2) (max (z-N+t) 0) ≤ middleY z t g h D := by
  obtain ⟨c, hc, _, _, hw⟩ := a.witness
  have hD := a.nonneg
  have hg := a.left
  have hr := a.reaches
  have hslack := row_slack (h := h) ht hu
  unfold middleY rowExcess
  rcases le_or_gt z g with hm | hm
  · rw [min_eq_right hm, max_eq_right (show z-N+t ≤ 0 by linarith)]
    linarith only [hD, hslack, min_le_left h z, min_le_right h z,
      min_le_right ((t-(2*z-1))/2) 0]
  rw [min_eq_left hm.le]
  have hN : max (z-N+t) 0 ≤ z-g := max_le (by linarith) (by linarith)
  rcases le_or_gt h z with hs | hs
  · rw [min_eq_left hs]
    have hE := a.basic
    rw [min_eq_left hs] at hE
    have hh : max z t = z := max_eq_left (hr.trans hs)
    rw [hh, lost, hh, max_eq_right (show min h ((1+t)/2)-z ≤ 0 by
      linarith only [min_le_left h ((1+t)/2), hs])]
    linarith only [hE, min_le_left ((t-(2*z-1))/2) (max (z-N+t) 0)]
  rw [min_eq_right hs.le]
  have hcut := row_cut ht hu hr hs.le
  rcases le_total z c with hh0 | hh0
  · rw [min_eq_right hh0] at hc
    linarith only [hN, hc, hslack, min_le_right ((t-(2*z-1))/2) (max (z-N+t) 0)]
  rw [min_eq_left hh0] at hc
  rcases hw with hh | hh | hh
  · linarith only [hN, hc, hh, hslack, min_le_right ((t-(2*z-1))/2) (max (z-N+t) 0)]
  · linarith only [hc, hh, hcut, min_le_left ((t-(2*z-1))/2) (max (z-N+t) 0)]
  · linarith only [hN, hc, hh, hcut, min_le_right ((t-(2*z-1))/2) (max (z-N+t) 0)]

/-- The second comparison uses the site connecting the two cutoffs. -/
theorem MiddleRow.second (a : MiddleRow z U M N t g h D) (ht : 2*z-1 ≤ t)
    (hu : t ≤ 1) (hβ : (1+U)/2-M ≤ 1) :
    max (t + ((1+U)/2-M) - z - max (N-t-z) 0) 0 ≤ middleY z t g h D := by
  obtain ⟨c, _, hc, hb, _⟩ := a.witness
  have hh : t + ((1+U)/2-M) ≤ g+2*D := by
    rcases le_total c (1-(D-t)) with h | h
    · rw [min_eq_left h] at hc
      linarith
    · rw [min_eq_right h] at hc
      linarith
  apply max_le
  · unfold middleY rowExcess
    have hg : g ≤ min g z + max (N-t-z) 0 := by
      rcases le_total g z with h | h
      · rw [min_eq_left h]; linarith only [le_max_right (N-t-z) 0]
      · rw [min_eq_right h]; linarith only [a.left, le_max_left (N-t-z) 0]
    linarith only [hh, hg, min_le_right h z, row_slack (h := h) ht hu]
  · exact (le_min (by linarith : 0 ≤ (t-(2*z-1))/2)
      (le_max_right (z-N+t) 0)).trans (a.first ht hu)

/-- A pointwise back row inequality.  The surplus in the second term
on the right is bounded by W₂ after exchanging slices. -/
theorem back_row {u P Q E : ℝ} (hp : min z (N-u) ≤ P) (he : max (P-Q) 0 ≤ E) :
    max (((3*z-1-M)-(u-M))/3-max ((u-M)+(M-U)+(U+z-N)) 0) 0 ≤
      E + max (Q-(1+u)/3) 0 := by
  have hh : ((3*z-1-M)-(u-M))/3-max ((u-M)+(M-U)+(U+z-N)) 0 =
      min z (N-u) - (1+u)/3 := by
    rcases le_total z (N-u) with h | h
    · rw [min_eq_left h, max_eq_right (show (u-M)+(M-U)+(U+z-N) ≤ 0 by linarith)]
      ring
    · rw [min_eq_right h, max_eq_left (show 0 ≤ (u-M)+(M-U)+(U+z-N) by linarith)]
      ring
  rw [hh]
  apply max_le
  · linarith only [hp, (le_max_left _ _).trans he, le_max_left (Q-(1+u)/3) 0]
  · exact add_nonneg ((le_max_right _ _).trans he) (le_max_right _ _)


/-- Integrate both middle inequalities and remove the triangle and
loss terms to recover the estimate on the middle excess. -/
theorem middle_total (q : Mesh 0 (U-(2*z-1))) (hz : z ≤ 1) (hU0 : 0 ≤ U) (hU : U ≤ 1)
    (hM : U ≤ M) (hk : q.Cut (U-z)) (cuts : MiddleCuts q (M-U) (U+z-N))
    (g h D : ℝ → ℝ)
    (row : ∀ t, 2*z-1 < t → t < U → MiddleRow z U M N t (g t) (h t) (D t)) :
    J (U-(2*z-1)) (M-U) (U+z-N) ≤
      q.eval (fun v => rowExcess z (g (U-v)) (h (U-v)) (D (U-v))) +
      loss z (U-(2*z-1)) - q.eval (fun v => lost z (U-v) (h (U-v))) := by
  rw [← loss_sum q hz hk, ← q.add, ← q.sub]
  apply middle_sum q (sub_nonneg.mpr hM) cuts
  · intro v hv hv'
    have ht : 2*z-1 < U-v := by linarith
    have ht' : U-v < U := by linarith
    have hh := (row (U-v) ht ht').first ht.le (ht'.trans_le hU).le
    rw [show U-(2*z-1)-v = U-v-(2*z-1) by ring,
      show U+z-N-v = z-N+(U-v) by ring]
    exact hh
  · intro v hv hv'
    have ht : 2*z-1 < U-v := by linarith
    have ht' : U-v < U := by linarith
    have hh := (row (U-v) ht ht').second ht.le (ht'.trans_le hU).le (by linarith only [hM, hU0])
    rw [show (U-(2*z-1))/2-(M-U)-v = U-v+((1+U)/2-M)-z by ring,
      show v-(U+z-N) = N-(U-v)-z by ring]
    exact hh

/-- The back estimate includes the compensating surplus reserved on
the front rows. Extend E and Q by zero beyond the last negative row. -/
theorem back_total (q : Mesh 0 (3*z-1-M))
    (cuts : BackCuts q (M-U) (U+z-N)) (P Q E : ℝ → ℝ)
    (hp : ∀ u, M < u → u < 3*z-1 → min z (N-u) ≤ P u)
    (he : ∀ u, M < u → u < 3*z-1 → max (P u-Q u) 0 ≤ E u) :
    V (3*z-1-M) (M-U) (U+z-N) ≤
      q.eval (fun w => E (M+w)) + q.eval (fun w => max (Q (M+w)-(1+(M+w))/3) 0) := by
  rw [← q.add]
  apply back_sum q cuts
  intro w hw hw'
  have ht : M < M+w := by linarith
  have ht' : M+w < 3*z-1 := by linarith
  have hh := back_row (M := M) (U := U) (hp (M+w) ht ht') (he (M+w) ht ht')
  rw [show M+w-M = w by ring] at hh
  exact hh

end OrdinalMST.Balance
end
