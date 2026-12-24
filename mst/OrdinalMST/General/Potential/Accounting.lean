import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Accounting for the refined general bound

All coefficients are exact rationals in ℝ. Rounding the end coefficient
*up* allows the join estimate to use only polynomial inequalities.
-/

namespace OrdinalMST

noncomputable section

def endCoeff : ℝ := 1550696 / 1000000
def heightCoeff : ℝ := 1775 / 1000
def attachCoeff : ℝ := 118 / 100
def stretchCoeff : ℝ := 1426 / 1000

/-- A potential bound in terms of the actual end weight, total
attachment, total shortening and credited chord length. -/
def budget (ends attachments shortening credit : ℝ) : ℝ :=
  endCoeff * ends + heightCoeff * attachCoeff * attachments +
  heightCoeff * stretchCoeff * shortening - (endCoeff - 1) * credit

/-- The comparison tree data that enter the final inequality.
The corresponding inequalities are proved from chains separately. -/
structure ComparisonBounds (M Δ A B ends attachments shortening credit : ℝ) : Prop where
  nonnegA : 0 ≤ A
  diameter : 0 ≤ Δ
  first : Δ ≤ B
  chords : B ≤ M
  endSum : ends ≤ 2 * M - A + B / 2
  attachSum : attachments ≤ B - Δ
  shortSum : shortening ≤ M - B
  retireSum : B ≤ credit

variable {M Δ A B ends attachments shortening credit : ℝ}

theorem budget_refined (hc : ComparisonBounds M Δ A B ends attachments shortening credit) :
    budget ends attachments shortening credit ≤
      563255 / 100000 * M - 21199 / 100000 * B -
      209450 / 100000 * Δ - 155069 / 100000 * A := by
  unfold budget endCoeff heightCoeff attachCoeff stretchCoeff
  rcases hc with ⟨hA, hΔ, hB, hM, hL, hH, hS, hR⟩
  linarith

theorem budget_general (hc : ComparisonBounds M Δ A B ends attachments shortening credit) :
    budget ends attachments shortening credit ≤
      563255 / 100000 * M - 230649 / 100000 * Δ := by
  linarith only [budget_refined hc, hc.first, hc.nonnegA]

end

end OrdinalMST
