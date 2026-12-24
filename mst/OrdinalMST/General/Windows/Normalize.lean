import OrdinalMST.General.Windows.ArmProfiles
import OrdinalMST.General.Windows.Envelope

/-!
# Normalizing an arm at arbitrary threshold

Coordinate translation and positive rescaling carry the arm to threshold
one. Distances and labels are divided by the same threshold, and every
empty-window strip is divided by its square. Replacing the pseudometric
on the same site type avoids assumptions on whether a point is repeated.
-/

namespace OrdinalMST.Window
noncomputable section

variable {V : Type*} {s A L : ℝ}

/-- Preserve the occurrence order and move the anchor to zero. -/
def Face.normalized (F : Face V) (A s : ℝ) : Face V where
  n := F.n
  site := F.site
  l := fun i => (F.l i-A)/s
  r := fun i => (F.r i-A)/s

private lemma min_scale (x y : ℝ) (hs : 0 < s) :
    min (x/s) (y/s) = min x y / s := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h hs.le)]
  · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h hs.le)]

private lemma min_normal (x y A : ℝ) (hs : 0 < s) :
    min ((x-A)/s) ((y-A)/s) = (min x y - A)/s := by
  rw [min_scale _ _ hs]
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (sub_le_sub_right h A)]
  · rw [min_eq_right h, min_eq_right (sub_le_sub_right h A)]

private lemma triangle_scale (x : ℝ) (hs : 0 < s) :
    max (x/s) 0 ^ 2 / 2 = max x 0 ^ 2 / 2 / s^2 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h hs.le)]
    simp
  · rw [max_eq_left h, max_eq_left (div_nonneg h hs.le), div_pow]
    ring

private lemma strip_scale (x y z A : ℝ) (hs : 0 < s) :
    strip ((x-A)/s) ((y-A)/s) ((z-A)/s) = strip x y z / s^2 := by
  unfold strip
  rw [← sub_div (z-A), ← sub_div (z-A), sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
    triangle_scale _ hs, triangle_scale _ hs, sub_div]

/-- The actual finite strip area has quadratic scaling, including the
exterior gap, clipping at the last singleton, and a possible tail. -/
theorem Face.armArea_normalized (F : Face V) (A L : ℝ) (hs : 0 < s) :
    (F.normalized A s).armArea (L/s) (1/2) = F.armArea L (A+s/2) / s^2 := by
  have hz : (1:ℝ)/2 = (A+s/2-A)/s := by
    rw [eq_div_iff hs.ne']
    ring
  have head :
      strip ((F.l 0-A)/s-L/s) ((F.l 0-A)/s) (min ((F.l 0-A)/s) (1/2)) =
        strip (F.l 0-L) (F.l 0) (min (F.l 0) (A+s/2)) / s^2 := by
    rw [← sub_div, show F.l 0-A-L = F.l 0-L-A by ring]
    conv_lhs =>
      arg 3
      rw [hz, min_normal _ _ _ hs]
    exact strip_scale _ _ _ _ hs
  have mid : (F.normalized A s).before (1/2) = F.before (A+s/2) / s^2 := by
    have div_sum (f : ℕ → ℝ) (n : ℕ) :
        (∑ i ∈ Finset.range n, f i) / s^2 = ∑ i ∈ Finset.range n, f i / s^2 := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, add_div, ih]
    simp only [before, normalized, area, div_sum]
    apply Finset.sum_congr rfl
    intro i _
    conv_lhs =>
      arg 3
      rw [hz, min_normal _ _ _ hs, min_normal _ _ _ hs]
    exact strip_scale _ _ _ _ hs
  have tail : max (1/2-(F.l F.n-A)/s) 0 ^ 2 / 2 =
      max (A+s/2-F.l F.n) 0 ^ 2 / 2 / s^2 := by
    conv_lhs =>
      rw [hz, ← sub_div, sub_sub_sub_cancel_right]
    exact triangle_scale _ hs
  unfold armArea
  rw [mid]
  simp only [normalized] at *
  rw [head, tail, add_div, add_div]

variable [PseudoMetricSpace V]

/-- Supply the four defining metric laws directly on the original site type. -/
def scaledMetric (V : Type*) [PseudoMetricSpace V] (hs : 0 < s) : PseudoMetricSpace V where
  dist x y := dist x y / s
  dist_self x := by simp
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle x y z) hs.le

variable {F : Face V}

theorem Ordered.normalized (h : Ordered F) (A : ℝ) (hs : 0 < s) :
    @Ordered V (scaledMetric V hs) (F.normalized A s) := by
  refine @Ordered.mk V (scaledMetric V hs) (F.normalized A s) ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [Face.normalized, h.first]
  · simp only [Face.normalized, h.last]
  · exact fun i hi => div_le_div_of_nonneg_right (sub_le_sub_right (h.valid i hi) A) hs.le
  · exact fun i j hij hj => div_le_div_of_nonneg_right
      (sub_le_sub_right (h.left i j hij hj) A) hs.le
  · exact fun i j hij hj => div_le_div_of_nonneg_right
      (sub_le_sub_right (h.right i j hij hj) A) hs.le
  · intro i j hij hj
    change dist (F.site i) (F.site j) / s ≤ (F.r j-A)/s-(F.l i-A)/s
    rw [← sub_div, sub_sub_sub_cancel_right]
    exact div_le_div_of_nonneg_right (h.outer i j hij hj) hs.le

theorem PairCondition.normalized (h : PairCondition F s) (A : ℝ) (hs : 0 < s) :
    @PairCondition V (scaledMetric V hs) (F.normalized A s) 1 := by
  intro i j hij hj hspan hgap
  change (F.r j-A)/s-(F.l i-A)/s < 1 at hspan
  rw [← sub_div, sub_sub_sub_cancel_right, div_lt_iff₀ hs, one_mul] at hspan
  change dist (F.site i) (F.site j) / s +
    min ((F.r i-A)/s-(F.l i-A)/s) ((F.r j-A)/s-(F.l j-A)/s) / 2 < (713/1000)*1 at hgap
  rw [← sub_div, ← sub_div, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right,
      min_scale _ _ hs, div_right_comm _ s 2, ← add_div, mul_one, div_lt_iff₀ hs] at hgap
  change (F.l j-A)/s-(F.r i-A)/s ≤ dist (F.site i) (F.site j) / s
  rw [← sub_div, sub_sub_sub_cancel_right]
  exact div_le_div_of_nonneg_right (h i j hij hj hspan hgap) hs.le


/-- Row-data obligation in the unit normalization with capped labels. -/
def HasNormalizedProfiles (V : Type*) [PseudoMetricSpace V] : Prop :=
  ∀ (a : Arm V) (i : ℕ), a.Keep i → 0 < a.l i → (∀ j < i, a.l j ≤ 0) →
    Nonempty (ArmProfiles (1-2*a.r i) (a.toFace.armArea (a.l 0-a.o) (1/2)))

theorem hasArmProfiles_of_normalized
    (h : ∀ m : PseudoMetricSpace V, @HasNormalizedProfiles V m) : HasArmProfiles V := by
  intro F u s L A b hs hL ord outside pairs _ hb upper prop ha hpos i hi hl hr hfirst
  have hext : ∀ j ≤ F.n, dist u (F.site j) / s ≤
      (F.r j-A)/s - ((F.l 0-A)/s - L/s) := by
    intro j hj
    rw [← sub_div (F.l 0-A), ← sub_div]
    apply div_le_div_of_nonneg_right _ hs.le
    linarith only [outside j hj]
  have hprop : ∀ i j, b j / s < dist i j / s → b i / s ≤ dist i j / s := by
    intro i j h'
    exact div_le_div_of_nonneg_right (prop i j ((div_lt_div_iff_of_pos_right hs).mp h')) hs.le
  have hstart : (F.l 0-A)/s - L/s ≤ 0 := by
    rw [← sub_div]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
  have hp : ∀ j ≤ F.n, 0 < (F.l j-A)/s → (F.r j-A)/s < 1/2 →
      1 ≤ (F.r j-A)/s + b (F.site j)/s := by
    intro j hj hlj hrj
    rw [lt_div_iff₀ hs] at hlj
    rw [div_lt_iff₀ hs] at hrj
    rw [← add_div, le_div_iff₀ hs]
    linarith only [hpos j hj (by linarith) (by linarith)]
  let a := @Arm.of_normalized V (scaledMetric V hs) (F.normalized A s) u (L/s)
    (fun j => b j/s) (div_nonneg hL hs.le) (ord.normalized A hs) hext
    (pairs.normalized A hs) (fun j => div_nonneg (hb j) hs.le)
    (fun j => div_le_div_of_nonneg_right (upper j) hs.le) hprop hstart hp
  have hir : (F.r i-A)/s < 1/2 := by rw [div_lt_iff₀ hs]; linarith
  have hil : 0 < (F.l i-A)/s := div_pos (sub_pos.mpr hl) hs
  have hj : ∀ j < i, (F.l j-A)/s ≤ 0 :=
    fun j h' => div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hfirst j h')) hs.le
  have data := h (scaledMetric V hs) a i ⟨hi, hir⟩ hil hj
  change Nonempty (ArmProfiles (1-2*((F.r i-A)/s))
    ((F.normalized A s).armArea ((F.l 0-A)/s-((F.l 0-A)/s-L/s)) (1/2))) at data
  rw [sub_sub_cancel, F.armArea_normalized A L hs,
    show 2*((F.r i-A)/s) = 2*(F.r i-A)/s by ring] at data
  exact data

/-- It suffices to construct the finite slice data on normalized arms.
Rescaling may change the pseudometric instance but not the underlying type. -/
theorem oneArm_of_normalized (h : ∀ m : PseudoMetricSpace V, @HasNormalizedProfiles V m) :
    OneArm V :=
  oneArm_of_profiles (hasArmProfiles_of_normalized h)

end
end OrdinalMST.Window
