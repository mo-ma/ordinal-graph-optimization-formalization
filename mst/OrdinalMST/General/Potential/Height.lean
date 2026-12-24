import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Heights of live runs

The end weights are `L` and `R`. Energy plus the squared contribution of
the largest attachment is `U`. The initial condition, a shortening, and a
concatenation all use the same maximal height test.

The finite-difference bound `J0_increment` replaces integration along an
inverse function. It works across both breakpoints, including zero ends.
-/

noncomputable section

namespace OrdinalMST

def J0 (L R s : ℝ) : ℝ :=
  s ^ 2 - 2 * min L (s / 2) ^ 2 - 2 * min R (s / 2) ^ 2

def Y (L R s : ℝ) : ℝ :=
  s + (L - min L (s / 2)) + (R - min R (s / 2))

/-- The largest nonnegative feasible height, with equality at the maximum. -/
structure IsHeight (L R U h : ℝ) : Prop where
  nonneg : 0 ≤ h
  eq : J0 L R h = U
  maximal : ∀ ⦃s : ℝ⦄, 0 ≤ s → J0 L R s ≤ U → s ≤ h

variable {L R U h z : ℝ}

private theorem clip_increment (L : ℝ) (hz : h ≤ z) :
    0 ≤ min L (z / 2) - min L (h / 2) ∧
    2 * (min L (z / 2) - min L (h / 2)) ≤ z - h := by
  rcases le_total L (h / 2) with hL | hL
  · rw [min_eq_left hL, min_eq_left (show L ≤ z / 2 by linarith)]
    constructor <;> linarith
  · rw [min_eq_right hL]
    constructor
    · exact sub_nonneg.mpr (le_min hL (by linarith))
    · linarith [min_le_right L (z / 2)]

theorem Y_increment (L R : ℝ) (hz : h ≤ z) :
    0 ≤ Y L R z - Y L R h ∧ Y L R z - Y L R h ≤ z - h := by
  obtain ⟨a, b⟩ := clip_increment L hz
  obtain ⟨c, d⟩ := clip_increment R hz
  unfold Y
  constructor <;> linarith

/-- On each side the clipped increment is between zero and half the
height increment. Its contribution to the quadratic gain is bounded below
by the corresponding linear term plus twice the square of its Y gain. -/
private theorem end_gain (L : ℝ) (hz : h ≤ z) :
    let y := (z - h) / 2 - (min L (z / 2) - min L (h / 2))
    2 * h * y + 2 * y ^ 2 ≤
      (z ^ 2 / 2 - 2 * min L (z / 2) ^ 2) - (h ^ 2 / 2 - 2 * min L (h / 2) ^ 2) := by
  dsimp only
  obtain ⟨ha, hb⟩ := clip_increment L hz
  have hc : 0 ≤ h - 2 * min L (h / 2) := by linarith [min_le_right L (h / 2)]
  nlinarith only [mul_nonneg ha hc, mul_nonneg ha (sub_nonneg.mpr hb)]

/-- A discrete bound for the exact amount of energy bought by an increase
in the height potential, valid even if the two heights straddle both ends. -/
theorem J0_increment (L R : ℝ) (hz : h ≤ z) :
    2 * h * (Y L R z - Y L R h) + (Y L R z - Y L R h) ^ 2 ≤
      J0 L R z - J0 L R h := by
  unfold J0 Y
  nlinarith only [end_gain L hz, end_gain R hz,
    sq_nonneg ((min L (z / 2) - min L (h / 2)) - (min R (z / 2) - min R (h / 2)))]

private theorem Y_branch (hb : 2 * min L R ≤ h) :
    Y L R h = max h (h / 2 + max L R) := by
  unfold Y
  rcases le_total L R with hLR | hRL
  · rw [min_eq_left hLR] at hb
    rw [max_eq_right hLR, min_eq_left (show L ≤ h / 2 by linarith)]
    rcases le_total R (h / 2) with hr | hr
    · rw [min_eq_left hr, max_eq_left (show h / 2 + R ≤ h by linarith)]
      ring
    · rw [min_eq_right hr, max_eq_right (show h ≤ h / 2 + R by linarith)]
      ring
  · rw [min_eq_right hRL] at hb
    rw [max_eq_left hRL, min_eq_left (show R ≤ h / 2 by linarith)]
    rcases le_total L (h / 2) with hl | hl
    · rw [min_eq_left hl, max_eq_left (show h / 2 + L ≤ h by linarith)]
      ring
    · rw [min_eq_right hl, max_eq_right (show h ≤ h / 2 + L by linarith)]
      ring

theorem Y_strict (hb : 2 * min L R ≤ h) (hz : h < z) :
    Y L R h < Y L R z := by
  rw [Y_branch hb, Y_branch (hb.trans hz.le)]
  exact max_lt (hz.trans_le (le_max_left _ _))
    (lt_of_lt_of_le (by linarith : h / 2 + max L R < z / 2 + max L R) (le_max_right _ _))

/-- Equality on the increasing branch implies maximality. -/
theorem isHeight_of_branch (h0 : 0 ≤ h) (hb : 2 * min L R ≤ h) (heq : J0 L R h = U) :
    IsHeight L R U h := by
  refine ⟨h0, heq, ?_⟩
  intro s _ hs
  by_contra hbad
  have hlt := lt_of_not_ge hbad
  have hp := sub_pos.mpr (Y_strict hb hlt)
  linarith only [heq, hs, J0_increment L R hlt.le, sq_pos_of_pos hp, mul_nonneg h0 hp.le]

theorem zero_height (hL : 0 ≤ L) (hR : 0 ≤ R) :
    IsHeight L R 0 (2 * min L R) := by
  apply isHeight_of_branch (by exact mul_nonneg (by norm_num) (le_min hL hR)) le_rfl
  unfold J0
  rw [min_eq_right (show 2 * min L R / 2 ≤ L by linarith [min_le_left L R]),
      min_eq_right (show 2 * min L R / 2 ≤ R by linarith [min_le_right L R])]
  ring

theorem IsHeight.unique (hh : IsHeight L R U h) (hz : IsHeight L R U z) : h = z :=
  le_antisymm (hz.maximal hh.nonneg hh.eq.le) (hh.maximal hz.nonneg hz.eq.le)

theorem IsHeight.branch (hh : IsHeight L R U h) : 2 * min L R ≤ h := by
  by_contra hn
  have hlt := lt_of_not_ge hn
  have hL : h / 2 ≤ L := by linarith [min_le_left L R]
  have hR : h / 2 ≤ R := by linarith [min_le_right L R]
  have h0 := hh.nonneg
  have hu : U = 0 := by
    rw [← hh.eq, J0, min_eq_right hL, min_eq_right hR]
    ring
  subst U
  exact hn (hh.unique (zero_height (by linarith) (by linarith))).ge

private theorem exists_height_ordered (hL : 0 ≤ L) (hLR : L ≤ R) (hU : 0 ≤ U) :
    ∃ h, IsHeight L R U h := by
  have hs := Real.sq_sqrt (show 0 ≤ 2 * U + 4 * L ^ 2 by nlinarith)
  have hlo : 2 * L ≤ Real.sqrt (2 * U + 4 * L ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  rcases le_total (Real.sqrt (2 * U + 4 * L ^ 2)) (2 * R) with hle | hge
  · refine ⟨_, isHeight_of_branch (Real.sqrt_nonneg (2 * U + 4 * L ^ 2))
      (by rw [min_eq_left hLR]; exact hlo) ?_⟩
    unfold J0
    rw [min_eq_left (show L ≤ Real.sqrt (2 * U + 4 * L ^ 2) / 2 by linarith),
        min_eq_right (show Real.sqrt (2 * U + 4 * L ^ 2) / 2 ≤ R by linarith)]
    linarith
  · have hs' := Real.sq_sqrt (show 0 ≤ U + 2 * L ^ 2 + 2 * R ^ 2 by nlinarith)
    have hhi : 2 * R ≤ Real.sqrt (U + 2 * L ^ 2 + 2 * R ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [sq_le_sq₀ (show 0 ≤ 2 * R by linarith) (Real.sqrt_nonneg _) |>.mpr hge]
    refine ⟨_, isHeight_of_branch (Real.sqrt_nonneg (U + 2 * L ^ 2 + 2 * R ^ 2))
      (by linarith [min_le_right L R]) ?_⟩
    unfold J0
    rw [min_eq_left (show L ≤ Real.sqrt (U + 2 * L ^ 2 + 2 * R ^ 2) / 2 by linarith),
        min_eq_left (show R ≤ Real.sqrt (U + 2 * L ^ 2 + 2 * R ^ 2) / 2 by linarith)]
    linarith

/-- Existence, including flat portions and vanishing end weights. -/
theorem exists_height (hL : 0 ≤ L) (hR : 0 ≤ R) (hU : 0 ≤ U) :
    ∃ h, IsHeight L R U h := by
  rcases le_total L R with hLR | hRL
  · exact exists_height_ordered hL hLR hU
  · obtain ⟨t, ht⟩ := exists_height_ordered hR hRL hU
    have swap (s : ℝ) : J0 L R s = J0 R L s := by unfold J0; ring
    refine ⟨t, ht.nonneg, (swap t).trans ht.eq, ?_⟩
    intro s hs hs'
    exact ht.maximal hs ((swap s).symm.le.trans hs')

/-- The increase in Y determines the entire updated height and energy. -/
theorem IsHeight.of_Y_eq {V : ℝ} (hh : IsHeight L R U h) (hz : IsHeight L R V z)
    (hy : Y L R h = Y L R z) : h = z ∧ U = V := by
  have he : h = z := by
    rcases lt_trichotomy h z with hlt | heq | hgt
    · exact ((Y_strict hh.branch hlt).ne hy).elim
    · exact heq
    · exact ((Y_strict hz.branch hgt).ne hy.symm).elim
  subst z
  exact ⟨rfl, hh.eq.symm.trans hz.eq⟩

/-- A prescribed nonnegative increase in Y can always be realized.
The inverse is affine on either side of twice the larger end weight. -/
theorem IsHeight.advance {t : ℝ} (hh : IsHeight L R U h) (ht : 0 ≤ t) :
    ∃ z, h + t ≤ z ∧ Y L R z = Y L R h + t ∧ IsHeight L R (J0 L R z) z := by
  let v := Y L R h + t
  let w := max L R
  have hv : h ≤ v := by
    unfold v
    rw [Y_branch hh.branch]
    exact (le_max_left _ _).trans (le_add_of_nonneg_right ht)
  have hv' : h / 2 + w ≤ v := by
    unfold v w
    rw [Y_branch hh.branch]
    exact (le_max_right _ _).trans (le_add_of_nonneg_right ht)
  obtain ⟨u, hu, hy⟩ : ∃ u, h ≤ u ∧ Y L R u = v := by
    rcases le_total (2 * w) v with hbig | hsmall
    · refine ⟨v, hv, ?_⟩
      rw [Y_branch (hh.branch.trans hv)]
      exact max_eq_left (by change v / 2 + w ≤ v; linarith)
    · have h' : h ≤ 2 * (v - w) := by linarith
      refine ⟨_, h', ?_⟩
      rw [Y_branch (hh.branch.trans h')]
      change max (2 * (v - w)) (2 * (v - w) / 2 + w) = v
      rw [max_eq_right (by linarith : 2 * (v - w) ≤ 2 * (v - w) / 2 + w)]
      ring
  change Y L R u = Y L R h + t at hy
  refine ⟨u, ?_, hy, isHeight_of_branch (hh.nonneg.trans hu) (hh.branch.trans hu) rfl⟩
  linarith only [hy, (Y_increment L R hu).2]

/-- A singleton with no attachment has Y equal to the sum of its two end weights. -/
theorem Y_initial (L R : ℝ) : Y L R (2 * min L R) = L + R := by
  unfold Y
  rw [min_eq_right (show 2 * min L R / 2 ≤ L by linarith [min_le_left L R]),
      min_eq_right (show 2 * min L R / 2 ≤ R by linarith [min_le_right L R])]
  ring

/-- The initial height dominates the attachment and restoring that
attachment costs at most its scaled height in Y. -/
theorem IsHeight.singleton {H : ℝ}
    (hh : IsHeight L R ((118 / 100) ^ 2 * H ^ 2) h)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hH : 0 ≤ H) :
    (118 / 100) * H ≤ h ∧ Y L R h ≤ L + R + (118 / 100) * H := by
  constructor
  · apply hh.maximal (by linarith)
    unfold J0
    linarith only [sq_nonneg (min L (118 / 100 * H / 2)),
      sq_nonneg (min R (118 / 100 * H / 2))]
  · have h0 := zero_height hL hR
    have hf := J0_increment L R hh.branch
    have hY := (Y_increment L R hh.branch).1
    rw [hh.eq, h0.eq, Y_initial] at hf
    rw [Y_initial] at hY
    have ht := mul_nonneg h0.nonneg hY
    nlinarith only [hf, ht, hH, hY]

/-- One update of the energy and width invariants. The area and width
changes are the geometric inputs about the shortening. -/
theorem IsHeight.shorten {E H δ k A A' : ℝ}
    (hh : IsHeight L R (E + (118 / 100) ^ 2 * H ^ 2) h)
    (hδ : 0 ≤ δ) (hk : k ≤ 713 / 1000 * h)
    (hE : 4 * A ≤ E) (hA : A' ≤ A + k * δ + δ ^ 2 / 2) :
    ∃ z E', IsHeight L R (E' + (118 / 100) ^ 2 * H ^ 2) z ∧
      Y L R z = Y L R h + 1426 / 1000 * δ ∧
      h + 1426 / 1000 * δ ≤ z ∧ 4 * A' ≤ E' ∧
      ∀ (a w w' : ℝ), 118 / 100 * a + 1426 / 1000 * w ≤ h → w' ≤ w + δ →
        118 / 100 * a + 1426 / 1000 * w' ≤ z := by
  have ht : 0 ≤ 1426 / 1000 * δ := by linarith
  obtain ⟨u, hu, hy, hi⟩ := hh.advance ht
  refine ⟨u, J0 L R u - (118 / 100) ^ 2 * H ^ 2, ?_, hy, hu, ?_, ?_⟩
  · rw [sub_add_cancel]
    exact hi
  · have hg := J0_increment L R (show h ≤ u by linarith)
    rw [hy, hh.eq] at hg
    linarith only [hg, hE, hA, mul_le_mul_of_nonneg_right hk hδ, sq_nonneg δ]
  · intro a w w' ha hw
    linarith only [ha, hw, hu]

/-- The new step's contribution pays for the two disappearing clipped
end weights. This proof also applies to an absent end specified by its
virtual weight. -/
theorem concat_height {w p q V Z : ℝ} (hw : 0 ≤ w)
    (hp : IsHeight L w U p) (hq : IsHeight w R V q) (hz : IsHeight L R Z z)
    (hu : U + 2 * w ^ 2 ≤ Z) (hv : V + 2 * w ^ 2 ≤ Z) :
    p ≤ z ∧ q ≤ z := by
  have hclip (s : ℝ) (hs : 0 ≤ s) :
      min w (s / 2) ^ 2 ≤ w ^ 2 :=
    pow_le_pow_left₀ (le_min hw (by linarith)) (min_le_left _ _) 2
  constructor
  · apply hz.maximal hp.nonneg
    have hp' := hp.eq
    unfold J0 at hp' ⊢
    linarith only [hp', hu, hclip p hp.nonneg, sq_nonneg (min R (p / 2))]
  · apply hz.maximal hq.nonneg
    have hq' := hq.eq
    unfold J0 at hq' ⊢
    linarith only [hq', hv, hclip q hq.nonneg, sq_nonneg (min L (q / 2))]

/-- Both energy and the maximal attachment persist under concatenation. -/
theorem concat_budgets {p q w E₁ E₂ H₁ H₂ A₁ A₂ : ℝ}
    (hw : 0 ≤ w) (h₁ : 0 ≤ H₁) (h₂ : 0 ≤ H₂) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hp : IsHeight L w (E₁ + (118 / 100) ^ 2 * H₁ ^ 2) p)
    (hq : IsHeight w R (E₂ + (118 / 100) ^ 2 * H₂ ^ 2) q)
    (hz : IsHeight L R (E₁ + E₂ + 2 * w ^ 2 + (118 / 100) ^ 2 * (max H₁ H₂) ^ 2) z)
    (ha₁ : 4 * A₁ ≤ E₁) (ha₂ : 4 * A₂ ≤ E₂) :
    p ≤ z ∧ q ≤ z ∧ 4 * (A₁ + A₂ + w ^ 2 / 2) ≤ E₁ + E₂ + 2 * w ^ 2 := by
  have hu := pow_le_pow_left₀ h₁ (le_max_left H₁ H₂) 2
  have hv := pow_le_pow_left₀ h₂ (le_max_right H₁ H₂) 2
  obtain ⟨hp', hq'⟩ := concat_height hw hp hq hz
    (by linarith only [hu, hE₂]) (by linarith only [hv, hE₁])
  exact ⟨hp', hq', by linarith only [ha₁, ha₂]⟩

end OrdinalMST
