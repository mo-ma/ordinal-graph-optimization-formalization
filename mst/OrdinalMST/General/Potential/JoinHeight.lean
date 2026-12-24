import OrdinalMST.General.Potential.Concat
import OrdinalMST.General.Potential.Height

/-!
# The concatenation update

These theorems connect the local potential inequality to the actual
energy and attachment update. The input heights may be in either order.
-/

namespace OrdinalMST

variable {L w R p q z E₁ E₂ H₁ H₂ : ℝ}

/-- Recover the height equation in the additive form used by the join lemma. -/
theorem IsHeight.square {h U : ℝ} (hh : IsHeight L R U h) :
    h^2 = U + 2*(min L (h/2))^2 + 2*(min R (h/2))^2 := by
  have he := hh.eq
  unfold J0 at he
  linarith only [he]

/-- A concatenation with the prescribed energy and attachment is at least
as tall as both children. Its run potential releases the smaller height. -/
theorem sharp_concat_height
    (hw : 0 ≤ w) (h₁ : 0 ≤ H₁) (h₂ : 0 ≤ H₂) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hp : IsHeight L w (E₁ + (118 / 100)^2 * H₁^2) p)
    (hq : IsHeight w R (E₂ + (118 / 100)^2 * H₂^2) q)
    (hz : IsHeight L R (E₁ + E₂ + 2*w^2 + (118 / 100)^2 * (max H₁ H₂)^2) z) :
    p ≤ z ∧ q ≤ z ∧ runF z L R + min p q ≤ runF p L w + runF q w R := by
  have hu := pow_le_pow_left₀ h₁ (le_max_left H₁ H₂) 2
  have hv := pow_le_pow_left₀ h₂ (le_max_right H₁ H₂) 2
  obtain ⟨hpz, hqz⟩ := concat_height hw hp hq hz
    (by linarith only [hu, hE₂]) (by linarith only [hv, hE₁])
  refine ⟨hpz, hqz, sharp_concat_unordered hp.nonneg hq.nonneg hw hpz hqz
    hp.square hq.square hz.square ?_⟩
  rcases le_total H₁ H₂ with h | h
  · rw [max_eq_right h]
    linarith only [sq_nonneg H₁]
  · rw [max_eq_left h]
    linarith only [sq_nonneg H₂]

/-- The updated height exists even for zero energy or zero boundary weights. -/
theorem exists_sharp_concat
    (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hw : 0 ≤ w) (h₁ : 0 ≤ H₁) (h₂ : 0 ≤ H₂) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hp : IsHeight L w (E₁ + (118 / 100)^2 * H₁^2) p)
    (hq : IsHeight w R (E₂ + (118 / 100)^2 * H₂^2) q) :
    ∃ z, IsHeight L R (E₁ + E₂ + 2*w^2 + (118 / 100)^2 * (max H₁ H₂)^2) z ∧
      p ≤ z ∧ q ≤ z ∧ runF z L R + min p q ≤ runF p L w + runF q w R := by
  have hU : 0 ≤ E₁ + E₂ + 2*w^2 + (118 / 100)^2 * (max H₁ H₂)^2 := by
    linarith only [hE₁, hE₂, sq_nonneg w, sq_nonneg (max H₁ H₂)]
  obtain ⟨t, ht⟩ := exists_height hL hR hU
  exact ⟨t, ht, sharp_concat_height hw h₁ h₂ hE₁ hE₂ hp hq ht⟩

end OrdinalMST
