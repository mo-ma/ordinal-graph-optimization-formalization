import OrdinalMST.General.Windows.BackMeshes

/-!
# Fixed breakpoints for the middle and back comparisons

Each list can be appended to the other partition requirements before
constructing the common mesh. Breakpoints outside the interval require
no subdivision.
-/

namespace OrdinalMST.Window.Arm
open Balance

theorem mkMiddleCuts (T ρ δ : ℝ) :
    ∃ ks : List ℝ, ∀ q : Mesh 0 T, (∀ x ∈ ks, q.Cut x) → MiddleCuts q ρ δ := by
  refine ⟨[(T/2-ρ+δ)/2, δ, 2*δ-T], ?_⟩
  intro q h
  exact ⟨h _ (by simp), h _ (by simp), h _ (by simp)⟩

theorem mkBackCuts (A ρ δ : ℝ) :
    ∃ ks : List ℝ, ∀ q : Mesh 0 A, (∀ x ∈ ks, q.Cut x) → BackCuts q ρ δ := by
  refine ⟨[(A-3*ρ-3*δ)/4, -ρ-δ], ?_⟩
  intro q h
  exact ⟨h _ (by simp), h _ (by simp)⟩

end OrdinalMST.Window.Arm
