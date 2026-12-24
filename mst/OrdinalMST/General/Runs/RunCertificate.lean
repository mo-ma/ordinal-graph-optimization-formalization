import OrdinalMST.General.Potential.Potential
import OrdinalMST.General.Potential.RunHistory
import OrdinalMST.General.Windows.Source

/-!
# From occurrence histories to the component potential

The run projections preserve the actual height and energy equations. The
merge-price lemma needs only the representative, the exhausted cuts and
the geometric estimate for each admissible source.
-/

noncomputable section

namespace OrdinalMST.RunHistory

variable {I : Type*} {att : I → ℝ} {xs ys : List (I × ℝ)} {L R A E H h : ℝ}

/-- Forget the individual occurrences for potential accounting. -/
def toRun (r : RunHistory att xs L R A E H h) : Run :=
  ⟨L, R, H, E, h, r.invariant.left, r.invariant.right,
    r.invariant.attachment, r.invariant.energy_nonneg, r.invariant.height⟩

theorem shorten_step (r : RunHistory att xs L R A E H h)
    {δ k A' : ℝ} (inc : I → ℝ) (hδ : 0 ≤ δ) (hk : k ≤ 713 / 1000 * h)
    (hi : ∀ i, 0 ≤ inc i ∧ inc i ≤ δ) (ha : 0 ≤ A') (hg : A' ≤ A + k * δ + δ ^ 2 / 2) :
    ∃ z E', ∃ s : RunHistory att (xs.map fun p => (p.1, p.2 + inc p.1)) L R A' E' H z,
      r.toRun.Shortens s.toRun δ := by
  obtain ⟨z, E', s, hy⟩ := r.can_shorten inc hδ hk hi ha hg
  exact ⟨z, E', s, hδ, rfl, rfl, rfl, hy⟩

theorem join_step {w A₁ A₂ E₁ E₂ H₁ H₂ p q : ℝ}
    (r : RunHistory att xs L w A₁ E₁ H₁ p)
    (s : RunHistory att ys w R A₂ E₂ H₂ q) :
    ∃ z, ∃ t : RunHistory att (xs ++ ys) L R (A₁ + A₂ + w ^ 2 / 2)
      (E₁ + E₂ + 2 * w ^ 2) (max H₁ H₂) z,
      r.toRun.Joins s.toRun t.toRun := by
  obtain ⟨z, t⟩ := r.can_join s
  exact ⟨z, t, rfl, rfl, rfl, rfl, rfl⟩

variable {V : Type*} [PseudoMetricSpace V] {a : V → ℝ} {sites : List (V × ℝ)}
  {g w : ℝ} {x v : V} {b : V → ℝ} {C : V → Prop}

/-- The occurrence-specific height inequality, maximality, and the upper
bound by the largest attachment all follow from the history. -/
theorem price (r : RunHistory a sites L R A E H h)
    (hv : (v, w) ∈ sites) (hσ : dist x v ≤ a v)
    (cuts : Finset ℝ) (labels : MergeLabels C x g b)
    (exhaust : ∀ X ∈ cuts, h < X)
    (arms : ∀ (y : V) (s : ℝ) (c : V → ℝ), MergeLabels C y s c → 0 < s → s ≤ g →
      (∀ X ∈ cuts, s ≤ X) → w + 2 * dist y v < 3 * s / 2 →
      s ^ 2 ≤ armEnergy E L R s + 2 * (max (w + 2 * dist y v - s) 0) ^ 2) :
    g ≤ h := by
  have hr := r.invariant
  obtain ⟨hw, _, hH, hbud⟩ := hr.each v w hv
  exact sharp_source cuts labels hr.left hr.right hw (hσ.trans hH)
    (by linarith only [hbud, hσ]) hr.height.maximal exhaust arms

end OrdinalMST.RunHistory
