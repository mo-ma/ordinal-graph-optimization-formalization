import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Joining runs in the general-metric proof

The end coefficient is rounded up to 1.550696, within the slack of
the final estimate. All arithmetic is exact. We prove the three cases
of the weighted join inequality by squaring, then account for the
change in the two outer clips without differentiating.
-/

namespace OrdinalMST

/-- The refined potential of a run before subtracting its height. -/
noncomputable def runF (h L R : ℝ) : ℝ :=
  (1550696/1000000 : ℝ) * (L+R) + (1775/1000 : ℝ) * (h - min L (h/2) - min R (h/2))

private theorem of_sq_bound {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  apply le_of_not_gt
  intro hgt
  have hx : 0 < x + y := by linarith
  linarith only [h, mul_pos (sub_pos.mpr hgt) hx]

/-- If both inner ends clip at the full edge length, scale the inequality
by one million. At p = q the gap between the squares is the square
(448608 q - 2550000 w)² plus a nonnegative multiple of q² - w².
The remaining term is a nonnegative multiple of p - q. -/
private theorem both_full {p q w f : ℝ} (hw : 0 ≤ w) (hwq : 2*w ≤ q) (hqp : q ≤ p)
    (hf : f^2 ≤ p^2 + q^2 - 2*w^2) :
    1775000*f ≤ 1775000*p + 775000*q - 448608*w := by
  refine of_sq_bound ?_ ?_
  · linarith only [hw, hwq, hqp]
  have hdiff := mul_nonneg (sub_nonneg.mpr hqp)
    (show 0 ≤ 775000*q - 448608*w by linarith only [hw, hwq])
  have hqw := mul_nonneg (show 0 ≤ q - w by linarith only [hw, hwq])
    (show 0 ≤ q + w by linarith only [hw, hwq])
  linarith only [hf, hdiff, hqw, sq_nonneg (448608*q - 2550000*w)]

/-- If both inner ends clip at half the corresponding height, replacing
the smaller height by the larger can only make the estimate harder. -/
private theorem both_half {p q w f : ℝ} (hq : 0 ≤ q) (hqp : q ≤ p) (hpw : p ≤ 2*w)
    (hf : f^2 ≤ (p^2 + q^2)/2 + 2*w^2) :
    1775000*f ≤ 3101392*w + 775000*p := by
  refine of_sq_bound ?_ ?_
  · linarith only [hq, hqp, hpw]
  have hp := hq.trans hqp
  have hqp' := mul_nonneg (sub_nonneg.mpr hqp) (add_nonneg hp hq)
  have hwp := mul_nonneg (sub_nonneg.mpr hpw)
    (show 0 ≤ 2*w + p by linarith only [hp, hpw])
  have hcross := mul_nonneg hp (sub_nonneg.mpr hpw)
  linarith only [hf, hqp', hwp, hcross, sq_nonneg p]

/-- Weighted join inequality for the inner ends. Any upper bound on
the square of the auxiliary height of this form suffices. -/
theorem sharp_join {p q w f : ℝ} (hq : 0 ≤ q) (hpq : q ≤ p) (hw : 0 ≤ w)
    (hf : f^2 ≤ p^2 + q^2 + 2*w^2 - 2*(min w (p/2))^2 - 2*(min w (q/2))^2) :
    0 ≤ 2*(1550696/1000000 : ℝ)*w +
      (1775/1000 : ℝ)*(p + q - min w (p/2) - min w (q/2) - f) - q := by
  rcases le_total (2*w) q with hsmall | hlarge
  · rw [min_eq_left (show w ≤ p/2 by linarith), min_eq_left (show w ≤ q/2 by linarith)]
      at hf ⊢
    have hb := both_full (f := f) hw hsmall hpq (by linarith only [hf])
    linarith only [hb]
  rw [min_eq_right (show q/2 ≤ w by linarith)] at hf ⊢
  rcases le_total (2*w) p with hmid | hbig
  · rw [min_eq_left (show w ≤ p/2 by linarith)] at hf ⊢
    -- Raise q to 2w. The new radicand is at least as large.
    have hcomp := mul_nonneg (sub_nonneg.mpr hlarge)
      (show 0 ≤ 2*w + q by linarith only [hq, hw])
    have hb := both_full (f := f) hw le_rfl hmid (by linarith only [hf, hcomp])
    linarith only [hb, hlarge]
  · rw [min_eq_right (show p/2 ≤ w by linarith)] at hf ⊢
    have hb := both_half (f := f) hq hpq hbig (by linarith only [hf])
    linarith only [hb, hpq]

/-- A derivative-free version of interpolation in the squared clips.
If the new height minus the clip increments still exceeds p, multiplying
each increment by z + f covers twice the corresponding change of squares. -/
private theorem outer_clips {p z u v u' v' S : ℝ}
    (hS : p^2 ≤ S) (hu : 2*u ≤ p) (hv : 2*v ≤ p)
    (hu' : 2*u' ≤ z) (hv' : 2*v' ≤ z) (hdu : u ≤ u') (hdv : v ≤ v')
    (hz : z^2 ≤ S + 2*(u'^2 - u^2) + 2*(v'^2 - v^2)) :
    ∃ f : ℝ, f^2 ≤ S ∧ z - (u'-u) - (v'-v) ≤ f := by
  let f := z - (u'-u) - (v'-v)
  rcases le_total f p with hfp | hpf
  · exact ⟨p, hS, hfp⟩
  refine ⟨f, ?_, le_rfl⟩
  have h₁ := mul_nonneg (sub_nonneg.mpr hdu)
    (show 0 ≤ z + f - 2*u' - 2*u by linarith only [hu, hu', hpf])
  have h₂ := mul_nonneg (sub_nonneg.mpr hdv)
    (show 0 ≤ z + f - 2*v' - 2*v by linarith only [hv, hv', hpf])
  dsimp [f] at h₁ h₂ ⊢
  linarith only [hz, h₁, h₂]

private theorem radicand_lower {p q w : ℝ} (hq : 0 ≤ q) (hpq : q ≤ p) (hw : 0 ≤ w) :
    p^2 ≤ p^2 + q^2 + 2*w^2 - 2*(min w (p/2))^2 - 2*(min w (q/2))^2 := by
  have h₁ : 0 ≤ min w (p/2) := le_min hw (by linarith)
  have h₂ : 0 ≤ min w (q/2) := le_min hw (by linarith)
  have hp' := mul_nonneg (sub_nonneg.mpr (min_le_left w (p/2))) (add_nonneg hw h₁)
  have hq' := mul_nonneg (sub_nonneg.mpr (min_le_right w (q/2)))
    (add_nonneg (show 0 ≤ q/2 by linarith) h₂)
  linarith only [hp', hq', sq_nonneg q]

/-- The full concatenation bound when the taller run is on the left.
The three equalities are the height equations. The only energy hypothesis
needed here is subadditivity with the additional charge for the joining edge. -/
theorem sharp_concat {p q w L R z U₁ U₂ U : ℝ}
    (hq : 0 ≤ q) (hpq : q ≤ p) (hw : 0 ≤ w) (hpz : p ≤ z)
    (h₁ : p^2 = U₁ + 2*(min L (p/2))^2 + 2*(min w (p/2))^2)
    (h₂ : q^2 = U₂ + 2*(min w (q/2))^2 + 2*(min R (q/2))^2)
    (h₃ : z^2 = U + 2*(min L (z/2))^2 + 2*(min R (z/2))^2)
    (hU : U ≤ U₁ + U₂ + 2*w^2) :
    runF z L R + q ≤ runF p L w + runF q w R := by
  have hdu := min_le_min_left L (show p/2 ≤ z/2 by linarith only [hpz])
  have hdv := min_le_min_left R (show q/2 ≤ z/2 by linarith only [hpz, hpq])
  obtain ⟨f, hf, hz⟩ := outer_clips (z := z) (radicand_lower hq hpq hw)
    (by linarith only [min_le_right L (p/2)])
    (by linarith only [min_le_right R (q/2), hpq])
    (by linarith only [min_le_right L (z/2)])
    (by linarith only [min_le_right R (z/2)]) hdu hdv
    (by linarith only [h₁, h₂, h₃, hU])
  unfold runF
  linarith only [hz, sharp_join hq hpq hw hf]

/-- Reflection allows either of the two runs to have the greater height. -/
theorem sharp_concat_unordered {p q w L R z U₁ U₂ U : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hw : 0 ≤ w) (hpz : p ≤ z) (hqz : q ≤ z)
    (h₁ : p^2 = U₁ + 2*(min L (p/2))^2 + 2*(min w (p/2))^2)
    (h₂ : q^2 = U₂ + 2*(min w (q/2))^2 + 2*(min R (q/2))^2)
    (h₃ : z^2 = U + 2*(min L (z/2))^2 + 2*(min R (z/2))^2)
    (hU : U ≤ U₁ + U₂ + 2*w^2) :
    runF z L R + min p q ≤ runF p L w + runF q w R := by
  rcases le_total q p with h | h
  · rw [min_eq_right h]
    exact sharp_concat hq h hw hpz h₁ h₂ h₃ hU
  · rw [min_eq_left h]
    have ht := sharp_concat (L := R) (R := L) (U₁ := U₂) (U₂ := U₁) (U := U)
      hp h hw hqz (by linarith only [h₂]) (by linarith only [h₁])
      (by linarith only [h₃]) (by linarith only [hU])
    unfold runF at ht ⊢
    linarith only [ht]

end OrdinalMST
