import OrdinalMST.General.Runs.Merges
import OrdinalMST.General.Potential.Resources
import OrdinalMST.General.Chains.Progress

/-!
# General metric theorem for certified scans

This intermediate result uses two lemmas. OneArm is the geometric
one-sided inequality with deferred shortcuts. Realized says that
the local run edits and geometric span updates can be carried out for
the supplied scan. CompleteArm and GeneralMetric prove these lemmas.
-/

noncomputable section

namespace OrdinalMST.RootedTree

open scoped Classical

variable {V : Type*} [Fintype V] [PseudoMetricSpace V] (T : RootedTree V)

def firstPiece (v : V) : Piece V where
  top := T.top v
  prev := T.parent v
  last := v
  span := T.weight v
  covers := le_rfl
  bottom := decide (T.tip (T.owner v) = v)

def pieces : List (Piece V) := T.sites.toList.map T.firstPiece

theorem initial_slack : slackSum T.pieces = T.M - T.B := by
  simp [slackSum, pieces, Function.comp_def, Piece.slack, firstPiece,
    Finset.sum_sub_distrib, T.progress_sum, M]

theorem initial_marks : markSum T.pieces = T.B := by
  simpa [markSum, pieces, Piece.mark, firstPiece, Function.comp_def] using T.mark_sum

/-- The dynamic construction associated with an arbitrary
scan. One projection records edits of component lists, the other the
length changes on chains. They agree on the shortening and retirement
totals. The projections do not contain any bounds on those totals. -/
def Realized (σ : Scan V) : Prop :=
  ∃ (ds : Forest) (d b : ℝ),
    Trace σ.rank (T.Covered σ.rank) T.initial ds σ.output d b ∧
    Flow T.pieces [] d b

/-- The stronger version retaining the contributions of chain chords
and initial edges. The endpoint t need not be a farthest vertex. -/
theorem refined_of_realized (σ : Scan V) (t : V)
    (arm : Window.OneArm V) (real : T.Realized σ) :
    edgeCost σ.output ≤ 563255 / 100000 * T.M - 21199 / 100000 * T.B -
      209450 / 100000 * dist T.root t - 155069 / 100000 * T.A := by
  obtain ⟨ds,d,b,trace,flow⟩ := real
  obtain ⟨hs, hb⟩ := flow.finish
  rw [T.initial_slack] at hs
  rw [T.initial_marks] at hb
  have useBudget := trace.cost_le_budget σ.legal T.initial_fresh (T.covered_price arm σ.legal)
  rw [T.initial_ends, T.initial_attachments] at useBudget
  exact useBudget.trans (budget_refined (T.comparison_bounds t hs hb.ge))

/-- Take T.root and t to be a diameter pair to recover the numerical
bound in the introduction, subject to the two explicit hypotheses. -/
theorem general_of_realized (σ : Scan V) (t : V)
    (arm : Window.OneArm V) (real : T.Realized σ) :
    edgeCost σ.output ≤ 563255 / 100000 * T.M - 230649 / 100000 * dist T.root t := by
  linarith only [T.refined_of_realized σ t arm real, T.diameter_le_B t, T.A_nonneg]

theorem distortion_of_realized (σ : Scan V)
    (arm : Window.OneArm V) (real : T.Realized σ) :
    edgeCost σ.output ≤ 563255 / 100000 * T.M := by
  simpa using T.general_of_realized σ T.root arm real

end OrdinalMST.RootedTree

end
