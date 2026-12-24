import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The three-range balance for deferred shortenings

This proves the last inequality in the area estimate of the sharper MST analysis
(`sharp:arm-target` in the paper).  The arguments use only ordered field
arithmetic.  In particular, all endpoint estimates are exact.  The cutoff
is characterized by `0 ≤ z` and `z ^ 2 = 1 / 2`.
-/

noncomputable section
namespace OrdinalMST.Balance

/-- Front rows.  Here the paper's e and a are 3/2 − 2z and 1 − z. -/
def B (z X : ℝ) : ℝ :=
  max (X - (3/2 - 2*z)) 0 ^ 2 / 3 - max (X - (1-z)) 0 ^ 2 / 2

/-- The middle row bound J*, with c = T/2 − ρ. -/
def J (T ρ δ : ℝ) : ℝ :=
  if δ ≤ 0 then max (T/2-ρ+δ) 0 ^ 2 / 4
  else if δ < T/2-ρ then (T/2-ρ)^2 / 2 - (T/2-ρ-δ)^2 / 4
  else if δ ≤ T/2 then δ^2 / 2
  else T^2 / 4 - max (T-δ) 0 ^ 2 / 2

/-- Back rows.  A is z − X. -/
def V (A ρ δ : ℝ) : ℝ :=
  if -ρ ≤ δ then max (A-3*ρ-3*δ) 0 ^ 2 / 24
  else A^2 / 6 - max (A+ρ+δ) 0 ^ 2 / 8

/-- The upper bound on the area loss. -/
def loss (z T : ℝ) : ℝ :=
  T^2 / 4 - max (T-(1-z)) 0 ^ 2 / 2

variable {z X T δ ρ A c H : ℝ}

private lemma sq_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : x^2 ≤ y^2 := by
  linarith only [mul_nonneg (sub_nonneg.mpr hxy) (add_nonneg hx (hx.trans hxy))]

private lemma clip_diff {x y : ℝ} (h : y ≤ x) :
    max x 0 - max y 0 ≤ x-y := by
  rcases le_total x 0 with h' | h'
  · rw [max_eq_right h', max_eq_right (h.trans h')]
    linarith
  · rw [max_eq_left h']
    linarith only [le_max_left y 0]

private lemma z_bounds (hz : 0 ≤ z) (he : z^2 = 1/2) :
    707/1000 ≤ z ∧ z ≤ 708/1000 := by
  constructor
  · by_contra! h
    linarith only [he, sq_mono hz h.le]
  · by_contra! h
    linarith only [he, sq_mono (by norm_num : (0:ℝ) ≤ 708/1000) h.le]

private lemma large_B (hz : 707/1000 ≤ z) (hX : 1-z ≤ X) :
    B z X = (2*z-1)^2/4 - (z-X)^2/6 := by
  unfold B
  rw [max_eq_left (show 0 ≤ X - (3/2 - 2*z) by linarith), max_eq_left (sub_nonneg.mpr hX)]
  ring

private lemma B_nonneg (hz : 707/1000 ≤ z) (hX : X ≤ z) : 0 ≤ B z X := by
  rcases le_total X (1-z) with h | h
  · unfold B
    rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [sq_nonneg (max (X - (3/2 - 2*z)) 0)]
  · rw [large_B hz h]
    linarith only [sq_mono (sub_nonneg.mpr hX) (show z-X ≤ 2*z-1 by linarith),
      sq_nonneg (2*z-1)]

private lemma V_nonneg (hA : 0 ≤ A) : 0 ≤ V A ρ δ := by
  unfold V
  split
  · exact div_nonneg (sq_nonneg _) (by norm_num)
  · have h : max (A+ρ+δ) 0 ≤ A := max_le (by linarith) hA
    linarith only [sq_mono (le_max_right _ _) h, sq_nonneg A]

private lemma loss_le : loss z T ≤ T^2/4 := by
  unfold loss
  linarith only [sq_nonneg (max (T-(1-z)) 0)]

/-! ## Endpoints of the middle bound -/

private lemma J_half (hT : 0 ≤ T) (hρ : 0 ≤ ρ) :
    J T ρ (T/2) = T^2/8 := by
  unfold J
  rcases eq_or_lt_of_le hT with ht | ht
  · subst T
    rw [if_pos (by norm_num : (0:ℝ)/2 ≤ 0),
      max_eq_right (show (0:ℝ)/2-ρ+0/2 ≤ 0 by linarith)]
    norm_num
  · rw [if_neg (by linarith : ¬ T/2 ≤ 0), if_neg (by linarith : ¬ T/2 < T/2-ρ),
      if_pos (le_refl _)]
    ring

/-- On the rightmost piece compare directly to the endpoints.  If the
back contribution is large then the far endpoint bound already holds.
Otherwise the difference of squares gives the near endpoint bound. -/
private lemma late (hT : 0 ≤ T) (hρ : 0 ≤ ρ) (hd : T/2 < δ) :
    T^2/4 ≤ J T ρ δ + V A ρ δ ∨
    J T ρ (T/2) + V A ρ (T/2) ≤ J T ρ δ + V A ρ δ := by
  have hj : J T ρ δ = T^2/4 - max (T-δ) 0 ^ 2 / 2 := by
    unfold J
    rw [if_neg (by linarith : ¬ δ ≤ 0), if_neg (by linarith : ¬ δ < T/2-ρ),
      if_neg (not_le.mpr hd)]
  rw [hj, J_half hT hρ, V, V, if_pos (show -ρ ≤ δ by linarith),
    if_pos (show -ρ ≤ T/2 by linarith)]
  rcases le_total T δ with h | h
  · left
    rw [max_eq_right (sub_nonpos.mpr h)]
    linarith only [sq_nonneg (max (A-3*ρ-3*δ) 0)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  let v := max (A-3*ρ-3*δ) 0
  let w := max (A-3*ρ-3*(T/2)) 0
  rcases le_total (4*(T-δ)) v with hv | hv
  · left
    linarith only [sq_mono (by linarith : 0 ≤ 4*(T-δ)) hv, sq_nonneg (T-δ)]
  · right
    have hw : w ≤ v + 3*(δ-T/2) := by
      have hh := clip_diff (show A-3*ρ-3*δ ≤ A-3*ρ-3*(T/2) by linarith)
      dsimp [v, w]
      linarith only [hh]
    have hsq := sq_mono (show 0 ≤ w from le_max_right _ _) hw
    linarith only [hsq, mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hd.le),
      sq_nonneg (δ-T/2)]

/-- For a negative δ one may clamp to the breakpoint −ρ provided
2(c − ρ) ≤ A. This avoids differentiating through positive parts. -/
private lemma clamp_left (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (hc : 2*(T/2-ρ-ρ) ≤ A) (hd : δ < -ρ) :
    J T ρ (-ρ) + V A ρ (-ρ) ≤ J T ρ δ + V A ρ δ := by
  rw [J, J, if_pos (show -ρ ≤ 0 by linarith), if_pos (show δ ≤ 0 by linarith),
    V, V, if_pos (le_refl _), if_neg (not_le.mpr hd)]
  rw [show A-3*ρ-3*(-ρ) = A by ring, max_eq_left hA]
  let x := max (T/2-ρ+δ) 0
  let y := max (A+ρ+δ) 0
  let w := max (T/2-ρ+ (-ρ)) 0
  have hw : 2*w ≤ A := by
    have : w ≤ A/2 := max_le (by linarith) (by linarith)
    linarith
  have hy : y ≤ A := max_le (by linarith) hA
  have hx : 2*x ≤ y := by
    have : x ≤ y/2 := max_le
      (by linarith only [hc, hd, show A+ρ+δ ≤ y from le_max_left _ _])
      (by linarith only [show 0 ≤ y from le_max_right _ _])
    linarith
  have hdif : w-x ≤ A-y := by
    rcases le_total (A+ρ+δ) 0 with h | h
    · have hy' : y = 0 := max_eq_right h
      linarith only [hy', hw, hA, show 0 ≤ x from le_max_right _ _]
    · have hy' : y = A+ρ+δ := max_eq_left h
      have h' : w-x ≤ T/2-ρ+ (-ρ)-(T/2-ρ+δ) :=
        clip_diff (by linarith : T/2-ρ+δ ≤ T/2-ρ+ (-ρ))
      linarith only [hy', h']
  linarith only [mul_nonneg (sub_nonneg.mpr hdif)
    (show 0 ≤ 2*(w+x) by linarith only [show 0 ≤ w from le_max_right _ _,
      show 0 ≤ x from le_max_right _ _]),
    mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ A+y-2*(w+x) by linarith only [hx, hw])]


/-! ## Large X -/

/-- Weighted Cauchy inequality with coefficients 15/2, 3 and 1. -/
private lemma weighted {t x y : ℝ} (hA : 0 ≤ A) (hs : 7*A ≤ 15/2*t+3*x+y) :
    A^2/6 ≤ t^2/4 + x^2/4 + y^2/24 := by
  linarith only [sq_mono (by linarith : 0 ≤ 7*A) hs, sq_nonneg A,
    sq_nonneg (3*t-15/2*x), sq_nonneg (6*t-15/2*y), sq_nonneg (6*x-3*y)]

private lemma large_between (hz : z ≤ 708/1000) (hx : X ≤ z)
    (hd : -(X-T) ≤ δ) (hn : δ ≤ 0) :
    (z-X)^2/6 ≤ (2*(1-z)-T)^2/4 + J T (X-T) δ + V (z-X) (X-T) δ := by
  rw [J, if_pos hn, V, if_pos hd]
  apply weighted (sub_nonneg.mpr hx)
  linarith only [hz, le_max_left (T/2-(X-T)+δ) 0, le_max_left (z-X-3*(X-T)-3*δ) 0]

private lemma large_negative (hz : z ≤ 708/1000) (hx : X ≤ z)
    (hTX : T ≤ X) (hTu : T ≤ 2*(1-z)) (hn : δ ≤ 0) :
    (z-X)^2/6 ≤ (2*(1-z)-T)^2/4 + J T (X-T) δ + V (z-X) (X-T) δ := by
  rcases le_or_gt (-(X-T)) δ with hd | hd
  · exact large_between hz hx hd hn
  rcases le_or_gt (2*(T/2-(X-T)-(X-T))) (z-X) with hc | hc
  · have hh := clamp_left (sub_nonneg.mpr hx) (sub_nonneg.mpr hTX) hc hd
    have hh' := large_between (T := T) hz hx (le_refl (-(X-T))) (by linarith)
    linarith only [hh, hh']
  rw [J, if_pos hn, V, if_neg (not_le.mpr hd)]
  let x := max (T/2-(X-T)+δ) 0
  have hy : max (z-X+(X-T)+δ) 0 ≤ x + (2*(1-z)-T) := by
    apply max_le
    · linarith only [hc, hx, hz, show T/2-(X-T)+δ ≤ x from le_max_left _ _]
    · linarith only [hTu, show 0 ≤ x from le_max_right _ _]
  linarith only [sq_mono (le_max_right _ _) hy, sq_nonneg (x-(2*(1-z)-T))]

/-- For X ≥ z/2 the part of the middle estimate between 0 and T/2
is at least its value at 0, after adding the back rows. -/
private lemma large_positive (hρ : 0 ≤ ρ) (hc : A-3*ρ ≤ 2*(T/2-ρ))
    (hd : 0 < δ) (hdT : δ ≤ T/2) :
    J T ρ 0 + V A ρ 0 ≤ J T ρ δ + V A ρ δ := by
  rw [J, if_pos (le_refl (0:ℝ)), J, if_neg (not_le.mpr hd),
    V, if_pos (show -ρ ≤ 0 by linarith), V, if_pos (show -ρ ≤ δ by linarith)]
  simp only [add_zero, mul_zero, sub_zero]
  let c := T/2-ρ
  let v := max (A-3*ρ) 0
  let w := max (A-3*ρ-3*δ) 0
  rcases lt_or_ge δ (T/2-ρ) with h | h
  · rw [if_pos h, max_eq_left (hd.trans h).le]
    have hv : v ≤ 2*c := max_le hc (by dsimp [c]; linarith)
    have hw : w ≤ 2*c-2*δ := max_le
      (by dsimp [c]; linarith) (by dsimp [c]; linarith)
    have hdif : v-w ≤ 3*δ := by
      dsimp [v, w]
      linarith only [clip_diff (show A-3*ρ-3*δ ≤ A-3*ρ by linarith)]
    have hpos : 0 ≤ v+w := add_nonneg (le_max_right _ _) (le_max_right _ _)
    have hsum := mul_nonneg hd.le (show 0 ≤ 4*c-2*δ-v-w by linarith only [hv, hw])
    dsimp [c] at hsum
    linarith only [mul_nonneg (sub_nonneg.mpr hdif) hpos, hsum]
  · rw [if_neg (not_lt.mpr h), if_pos hdT]
    have hv : v ≤ 2*δ := max_le (by linarith) (by linarith)
    have hh : max (T/2-ρ) 0 ≤ δ := max_le h hd.le
    linarith only [sq_mono (le_max_right _ _) hv, sq_mono (le_max_right _ _) hh,
      sq_nonneg δ, sq_nonneg w]

/-- Case 2 of the three-range balance. -/
theorem case_two (hz : 0 ≤ z) (he : z^2 = 1/2) (hX : z/2 ≤ X)
    (hXz : X ≤ z) (hT : 0 ≤ T) (hTX : T ≤ X) (hTu : T ≤ 2*(1-z)) :
    loss z T ≤ B z X + J T (X-T) δ + V (z-X) (X-T) δ := by
  obtain ⟨hl, hu⟩ := z_bounds hz he
  have hB : B z X = (1-z)^2/2 - (z-X)^2/6 := by
    rw [large_B hl (by linarith)]
    linarith only [he]
  have hb : (1-z)^2/4 ≤ B z X := by
    linarith only [hB, he, hu, sq_mono (sub_nonneg.mpr hXz)
      (show z-X ≤ z/2 by linarith)]
  have hV := V_nonneg (ρ := X-T) (δ := δ) (sub_nonneg.mpr hXz)
  have hρ := sub_nonneg.mpr hTX
  rcases lt_or_ge (T/2) δ with hd | hd
  · have hh : T^2/8 ≤ J T (X-T) δ + V (z-X) (X-T) δ := by
      rcases late (A := z-X) hT hρ hd with h | h
      · linarith only [h, sq_nonneg T]
      · rw [J_half hT hρ] at h
        linarith only [h, V_nonneg (ρ := X-T) (δ := T/2) (sub_nonneg.mpr hXz)]
    unfold loss
    rcases le_total T (1-z) with ht | ht
    · linarith only [hb, hh, sq_mono hT ht, sq_nonneg T,
        sq_nonneg (max (T-(1-z)) 0)]
    · rw [max_eq_left (sub_nonneg.mpr ht)]
      linarith only [hb, hh, sq_nonneg (3*T-4*(1-z)), sq_nonneg (1-z)]
  have hcore : (z-X)^2/6 ≤ (2*(1-z)-T)^2/4 + J T (X-T) δ + V (z-X) (X-T) δ := by
    rcases le_or_gt δ 0 with hn | hn
    · exact large_negative hu hXz hTX hTu hn
    have hm := large_positive (A := z-X) hρ (by linarith) hn hd
    have h0 := large_negative hu hXz hTX hTu (le_refl (0:ℝ))
    linarith only [hm, h0]
  rcases le_or_gt (1-z) T with ht | ht
  · unfold loss
    rw [max_eq_left (sub_nonneg.mpr ht)]
    linarith only [hB, hcore]
  have hj : 0 ≤ J T (X-T) δ := by
    unfold J
    split
    · exact div_nonneg (sq_nonneg _) (by norm_num)
    split
    · next hn hc =>
        linarith only [sq_mono (sub_nonneg.mpr hc.le)
          (show T/2-(X-T)-δ ≤ T/2-(X-T) by linarith), sq_nonneg (T/2-(X-T))]
    · exact div_nonneg (sq_nonneg _) (by norm_num)
  linarith only [hb, hj, hV, loss_le (z := z) (T := T), sq_mono hT ht.le]


/-! ## Small X: quadratic comparisons for the three minima -/

/-- Completing the square on the interval where just the first
positive part in B is active. -/
private lemma middle_square (hu : z ≤ 708/1000) (he : z^2 = 1/2) (x : ℝ) :
    0 ≤ (x-(3/2-2*z))^2/3 + (7*z^2-32*z*x+10*x^2)/186 := by
  linarith only [hu, he, sq_nonneg (144*x-(32*z+124*(3/2-2*z)))]

private lemma front_poly (hl : 707/1000 ≤ z) (hu : z ≤ 708/1000)
    (he : z^2 = 1/2) (hX : X ≤ z/2) :
    0 ≤ B z X + (7*z^2-32*z*X+10*X^2)/186 := by
  rcases le_or_gt X (1-z) with ha | ha
  · unfold B
    rw [max_eq_right (sub_nonpos.mpr ha)]
    rcases le_or_gt X (3/2-2*z) with h | h
    · rw [max_eq_right (sub_nonpos.mpr h)]
      have hh := mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ 32*z-10*(X+(3/2-2*z)) by linarith)
      linarith only [hh, he, hu]
    · rw [max_eq_left (sub_nonneg.mpr h.le)]
      linarith only [middle_square hu he X]
  · rw [large_B hl ha.le]
    have hh := mul_nonneg (sub_nonneg.mpr ha.le)
      (show 0 ≤ 30*z-21*(X+(1-z)) by linarith)
    linarith only [middle_square hu he (1-z), hh]

/-- The middle minimum, at δ = c. -/
private lemma row_two (hl : 707/1000 ≤ z) (hu : z ≤ 708/1000)
    (he : z^2 = 1/2) (hX : X ≤ z/2) (c : ℝ) :
    (X+c)^2/9 ≤ B z X + c^2/2 + (z-2*X-c)^2/24 := by
  linarith only [front_poly hl hu he hX, sq_nonneg (31*c-3*z-2*X)]

/-- The last minimum. For X ≥ a the unconstrained quadratic bound
in c already suffices. Below a the constraint c ≥ H is active. -/
private lemma row_three (hl : 707/1000 ≤ z) (hu : z ≤ 708/1000)
    (he : z^2 = 1/2) (hX : X ≤ z/2) (hc : z-2*X ≤ c) :
    (X+c)^2/9 ≤ B z X + c^2/2 - (c-(z-2*X))^2/12 := by
  rcases le_or_gt (1-z) X with ha | ha
  · rw [large_B hl ha]
    have hh := mul_nonneg (sub_nonneg.mpr ha)
      (show 0 ≤ 18*z-19*(X+(1-z)) by linarith)
    linarith only [he, hl, hh, sq_nonneg (11*c-(4*X-3*(z-2*X)))]
  · have hh := mul_nonneg (sub_nonneg.mpr hc)
      (show 0 ≤ 28*(z-2*X)-8*X by linarith)
    linarith only [row_two hl hu he hX (z-2*X), hh, sq_nonneg (c-(z-2*X))]

/-- Transport a bound from S down to T for a clipped quadratic.
The slope 3 is small enough compared with √(42/4). -/
private lemma lower_target {S d b : ℝ} (hT : 0 ≤ T) (hts : T ≤ S) (hb : 0 ≤ b)
    (hs : S^2/4 ≤ b + max (d+3*S) 0 ^ 2/42) :
    T^2/4 ≤ b + max (d+3*T) 0 ^ 2/42 := by
  let u := max (d+3*T) 0
  let v := max (d+3*S) 0
  rcases le_or_gt (13/4*T) u with h | h
  · linarith only [hb, sq_mono (by linarith : 0 ≤ 13/4*T) h, sq_nonneg T]
  have hd : v-u ≤ 3*(S-T) := by
    dsimp [v, u]
    linarith only [clip_diff (show d+3*T ≤ d+3*S by linarith)]
  have hpos : 0 ≤ v+u := add_nonneg (le_max_right _ _) (le_max_right _ _)
  have hsum : v+u ≤ 13/4*(S+T) := by linarith only [hd, h, hts]
  linarith only [hs, mul_nonneg (sub_nonneg.mpr hd) hpos,
    mul_nonneg (sub_nonneg.mpr hts) (sub_nonneg.mpr hsum), sq_mono hT hts]

private lemma row_one (hl : 707/1000 ≤ z) (hu : z ≤ 708/1000)
    (he : z^2 = 1/2) (hX : X ≤ z/2) (hT : 0 ≤ T)
    (hc : T/2-(X-T) ≤ (z-2*X)/5) :
    T^2/4 ≤ B z X + max (z-X-3*(X-T)) 0 ^ 2/42 := by
  let S := 2/3*(X+(z-2*X)/5)
  have hs : T ≤ S := by dsimp [S]; linarith
  have hb := B_nonneg hl (show X ≤ z by linarith)
  rw [show z-X-3*(X-T) = (z-4*X)+3*T by ring]
  apply lower_target hT hs hb
  rw [max_eq_left (show 0 ≤ z-4*X+3*S by dsimp [S]; linarith)]
  dsimp [S]
  linarith only [row_two hl hu he hX ((z-2*X)/5)]


/-! ## Small X: lower bounds on the middle and back rows together -/

private lemma small_negative_aux (hρ : 0 ≤ ρ) (hc : 2*(T/2-ρ) ≤ A-3*ρ)
    (hd : -ρ ≤ δ) (hn : δ ≤ 0) :
    J T ρ 0 + V A ρ 0 ≤ J T ρ δ + V A ρ δ := by
  rw [J, if_pos (le_refl (0:ℝ)), J, if_pos hn,
    V, if_pos (show -ρ ≤ 0 by linarith), V, if_pos hd]
  simp only [mul_zero, add_zero, sub_zero]
  rcases le_or_gt (T/2-ρ) 0 with h | h
  · rw [max_eq_right h]
    have hv : max (A-3*ρ) 0 ≤ max (A-3*ρ-3*δ) 0 :=
      max_le_max (by linarith) le_rfl
    linarith only [sq_mono (le_max_right _ _) hv, sq_nonneg (max (T/2-ρ+δ) 0)]
  rw [max_eq_left h.le, max_eq_left (show 0 ≤ A-3*ρ by linarith),
    max_eq_left (show 0 ≤ A-3*ρ-3*δ by linarith)]
  let w := max (T/2-ρ+δ) 0
  have hw : T/2-ρ+δ ≤ w := le_max_left _ _
  have hh := mul_nonneg h.le (sub_nonneg.mpr hw)
  linarith only [hh, mul_nonneg (neg_nonneg.mpr hn) (sub_nonneg.mpr hc),
    sq_nonneg δ, sq_nonneg (w-(T/2-ρ))]

private lemma small_negative (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (hc : 2*(T/2-ρ) ≤ A-3*ρ) (hn : δ ≤ 0) :
    J T ρ 0 + V A ρ 0 ≤ J T ρ δ + V A ρ δ := by
  rcases le_or_gt (-ρ) δ with hd | hd
  · exact small_negative_aux hρ hc hd hn
  exact (small_negative_aux hρ hc (le_refl (-ρ)) (by linarith)).trans
    (clamp_left hA hρ (by linarith) hd)

private lemma J_first (hd : 0 ≤ δ) (hc : δ ≤ T/2-ρ) (hρ : 0 ≤ ρ) :
    J T ρ δ = (T/2-ρ)^2/2 - (T/2-ρ-δ)^2/4 := by
  unfold J
  rcases eq_or_lt_of_le hd with h | h
  · rw [if_pos h.ge, max_eq_left (show 0 ≤ T/2-ρ+δ by linarith), ← h]
    ring
  rw [if_neg (not_le.mpr h)]
  rcases lt_or_eq_of_le hc with hc' | hc'
  · rw [if_pos hc']
  · rw [if_neg (not_lt.mpr hc'.ge), if_pos (show δ ≤ T/2 by linarith), hc']
    ring

private lemma J_second (hd : 0 ≤ δ) (hc : T/2-ρ ≤ δ) (ht : δ ≤ T/2) :
    J T ρ δ = δ^2/2 := by
  unfold J
  rcases eq_or_lt_of_le hd with h | h
  · rw [if_pos h.ge, max_eq_right (show T/2-ρ+δ ≤ 0 by linarith), ← h]
    ring
  rw [if_neg (not_le.mpr h), if_neg (not_lt.mpr hc), if_pos ht]

private lemma first_min (hd : 0 ≤ δ) (ht : δ ≤ T/2) (hρ : 0 ≤ ρ) :
    max (A-3*ρ) 0 ^ 2 / 42 ≤ J T ρ δ + V A ρ δ := by
  have hj : δ^2/2 ≤ J T ρ δ := by
    rcases le_total δ (T/2-ρ) with h | h
    · rw [J_first hd h hρ]
      linarith only [mul_nonneg (sub_nonneg.mpr h)
        (show 0 ≤ T/2-ρ+3*δ by linarith)]
    · exact (J_second hd h ht).ge
  rw [V, if_pos (show -ρ ≤ δ by linarith)]
  let v := max (A-3*ρ-3*δ) 0
  have hv : max (A-3*ρ) 0 ≤ v+3*δ := max_le
    (by linarith only [show A-3*ρ-3*δ ≤ v from le_max_left _ _])
    (by linarith only [hd, show 0 ≤ v from le_max_right _ _])
  linarith only [hj, sq_mono (le_max_right _ _) hv, sq_nonneg (4*δ-v)]

/-- On the first piece of J, completing the square in δ leaves
3(δ−H)²/24. Clipping can consume at most one third of it. -/
private lemma first_piece {d : ℝ} (hd : d ≤ c) :
    c^2/2 - (c-H)^2/12 + (d-H)^2/12 ≤
      c^2/2 - (c-d)^2/4 + max (2*c+H-3*d) 0 ^ 2/24 := by
  rcases le_total 0 (2*c+H-3*d) with h | h
  · rw [max_eq_left h]
    linarith only [sq_nonneg (d-H)]
  · rw [max_eq_right h]
    have hsq := sq_mono (neg_nonneg.mpr h) (show -(2*c+H-3*d) ≤ d-H by linarith)
    linarith only [hsq]

private lemma second_min (hd : 0 ≤ δ) (ht : δ ≤ T/2) (hρ : 0 ≤ ρ)
    (hA : A-3*ρ = 2*(T/2-ρ)+H) (hl : H/5 ≤ T/2-ρ) (hu : T/2-ρ ≤ H) :
    (T/2-ρ)^2/2 + (H-(T/2-ρ))^2/24 ≤ J T ρ δ + V A ρ δ := by
  rw [V, if_pos (show -ρ ≤ δ by linarith), hA]
  let c := T/2-ρ
  rcases le_total δ (T/2-ρ) with h | h
  · rw [J_first hd h hρ, max_eq_left (show 0 ≤ 2*(T/2-ρ)+H-3*δ by linarith)]
    linarith only [sq_mono (sub_nonneg.mpr hu) (show H-(T/2-ρ) ≤ H-δ by linarith)]
  · rw [J_second hd h ht]
    let v := max (2*c+H-3*δ) 0
    have hv : 0 ≤ v-(H-c)+3*(δ-c) := by
      linarith only [show 2*c+H-3*δ ≤ v from le_max_left _ _]
    have h1 := mul_nonneg (sub_nonneg.mpr hu) hv
    have h2 := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 5*c-H by dsimp [c]; linarith)
    have h3 := sq_nonneg (δ-c)
    have h4 := sq_nonneg (v-(H-c))
    dsimp [v, c] at h1 h2 h3 h4
    linarith only [h1, h2, h3, h4]

private lemma third_min (hd : 0 ≤ δ) (ht : δ ≤ T/2) (hρ : 0 ≤ ρ)
    (hA : A-3*ρ = 2*(T/2-ρ)+H) (hpos : 0 ≤ T/2-ρ) :
    (T/2-ρ)^2/2 - (T/2-ρ-H)^2/12 ≤ J T ρ δ + V A ρ δ := by
  rw [V, if_pos (show -ρ ≤ δ by linarith), hA]
  rcases le_total δ (T/2-ρ) with h | h
  · rw [J_first hd h hρ]
    linarith only [first_piece (H := H) h, sq_nonneg (δ-H)]
  · rw [J_second hd h ht]
    linarith only [sq_mono hpos h, sq_nonneg (T/2-ρ-H),
      sq_nonneg (max (2*(T/2-ρ)+H-3*δ) 0)]


private lemma small_core (hl : 707/1000 ≤ z) (hu : z ≤ 708/1000) (he : z^2 = 1/2)
    (hX : X ≤ z/2) (hT : 0 ≤ T) (hTX : T ≤ X) (hd : 0 ≤ δ) (ht : δ ≤ T/2) :
    T^2/4 ≤ B z X + J T (X-T) δ + V (z-X) (X-T) δ := by
  have hρ := sub_nonneg.mpr hTX
  have ha : z-X-3*(X-T) = 2*(T/2-(X-T))+(z-2*X) := by ring
  rcases le_total (T/2-(X-T)) ((z-2*X)/5) with hc | hc
  · linarith only [row_one hl hu he hX hT hc, first_min (A := z-X) hd ht hρ]
  rcases le_total (T/2-(X-T)) (z-2*X) with h | h
  · linarith only [row_two hl hu he hX (T/2-(X-T)), second_min hd ht hρ ha hc h]
  · linarith only [row_three hl hu he hX h, third_min hd ht hρ ha (by linarith)]

/-- Case 1. The bound in this range does not need the subtraction in the loss. -/
theorem case_one (hz : 0 ≤ z) (he : z^2 = 1/2) (hX : X ≤ z/2)
    (hT : 0 ≤ T) (hTX : T ≤ X) :
    T^2/4 ≤ B z X + J T (X-T) δ + V (z-X) (X-T) δ := by
  obtain ⟨hl, hu⟩ := z_bounds hz he
  have hρ := sub_nonneg.mpr hTX
  have hA : 0 ≤ z-X := by linarith
  rcases le_or_gt δ 0 with hd | hd
  · have h0 := small_core hl hu he hX hT hTX (le_refl (0:ℝ)) (by linarith)
    have h1 := small_negative hA hρ (show 2*(T/2-(X-T)) ≤ z-X-3*(X-T) by linarith) hd
    linarith only [h0, h1]
  rcases le_or_gt δ (T/2) with ht | ht
  · exact small_core hl hu he hX hT hTX hd.le ht
  rcases late (A := z-X) hT hρ ht with h | h
  · linarith only [h, B_nonneg hl (show X ≤ z by linarith)]
  · linarith only [h, small_core hl hu he hX hT hTX (by linarith) (le_refl (T/2))]

/-- The three lower bounds pay for all the loss.  In the application
T = U − (2z − 1), so U ≤ 1 gives the upper bound on T. -/
theorem balance (hz : 0 ≤ z) (he : z^2 = 1/2)
    (hXz : X ≤ z) (hT : 0 ≤ T) (hTX : T ≤ X) (hTu : T ≤ 2*(1-z)) :
    loss z T ≤ B z X + J T (X-T) δ + V (z-X) (X-T) δ := by
  rcases le_total X (z/2) with hX | hX
  · exact loss_le.trans (case_one hz he hX hT hTX)
  · exact case_two hz he hX hXz hT hTX hTu

end OrdinalMST.Balance
