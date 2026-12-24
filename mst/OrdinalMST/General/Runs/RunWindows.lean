import OrdinalMST.General.Runs.RunCertificate
import OrdinalMST.General.Windows.TwoArms

/-!
# A price bound from the deferred one-arm estimate

The representative is an original occurrence. Its interval need not be
a member of the retained sequence used to measure window area.
-/

namespace OrdinalMST.RunHistory

open Window

variable {V : Type*} [PseudoMetricSpace V] {a : V → ℝ} {sites : List (V × ℝ)}
  {L R A E H h g lv rv : ℝ} {x v : V} {b : V → ℝ} {C : V → Prop} {F : Face V}

/-- Two applications of the one-sided estimate suffice at each admissible
source. A virtual right end is paid for by its length alone. -/
theorem price_of_windows (r : RunHistory a sites L R A E H h)
    (hv : (v, rv - lv) ∈ sites) (hσ : dist x v ≤ a v)
    (cuts : Finset ℝ) (labels : MergeLabels C x g b)
    (exhaust : ∀ X ∈ cuts, h < X) (one : OneArm V)
    (ord : Ordered F) (place : Placed F v lv rv)
    (left : ∃ u, Exterior F C v rv L u)
    (right : g / 2 ≤ R ∨ ∃ u, Exterior F.rev C v (-lv) R u)
    (hA : A = area F.l F.r F.n) (reg : Registered F cuts) :
    g ≤ h := by
  have hr := r.invariant
  have hE := hr.energy
  rw [hA] at hE
  apply r.price hv hσ cuts labels exhaust
  intro y s c hy hs hsg gap hw
  have right' : s / 2 ≤ R ∨ ∃ u, Exterior F.rev C v (-lv) R u := by
    rcases right with hlarge | hex
    · exact Or.inl (by linarith only [hlarge, hsg])
    · exact Or.inr hex
  exact ordered_two_arms one ord place hr.left hr.right left right' hE hy hs
    (reg.pairs gap) hw

end OrdinalMST.RunHistory
