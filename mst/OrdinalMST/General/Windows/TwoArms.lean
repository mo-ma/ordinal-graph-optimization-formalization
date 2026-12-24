import OrdinalMST.General.Windows.Source

/-!
# Two arms from a one-sided window bound

The coordinates of a representative are independent of the retained list,
so this argument applies even after its interval has been removed. For each
arm we choose the rightmost possible far anchor on the corresponding side
of the representative. Reflection reverses the order of retained sites
and interchanges the coordinates with a sign change.
-/

namespace OrdinalMST.Window

noncomputable section

variable {V : Type*}

/-- Occurrences zero through n, with both boundary singletons retained. -/
structure Face (V : Type*) where
  n : ℕ
  site : ℕ → V
  l : ℕ → ℝ
  r : ℕ → ℝ

def Face.rev (F : Face V) : Face V where
  n := F.n
  site := fun i => F.site (F.n - i)
  l := fun i => -F.r (F.n - i)
  r := fun i => -F.l (F.n - i)

/-- Empty windows ending by Z, restricted to the run itself. -/
def Face.before (F : Face V) (Z : ℝ) : ℝ :=
  area F.l (fun i => min (F.r i) (min (F.l F.n) Z)) F.n

/-- Include the exterior gap and the possible tail past the last site.
The two singleton boundaries prevent empty windows crossing either one. -/
def Face.armArea (F : Face V) (L Z : ℝ) : ℝ :=
  strip (F.l 0 - L) (F.l 0) (min (F.l 0) Z) +
    F.before Z + max (Z - F.l F.n) 0 ^ 2 / 2

variable [PseudoMetricSpace V]

structure Ordered (F : Face V) : Prop where
  first : F.r 0 = F.l 0
  last : F.r F.n = F.l F.n
  valid : ∀ i ≤ F.n, F.l i ≤ F.r i
  left : ∀ i j, i ≤ j → j ≤ F.n → F.l i ≤ F.l j
  right : ∀ i j, i ≤ j → j ≤ F.n → F.r i ≤ F.r j
  outer : ∀ i j, i ≤ j → j ≤ F.n → dist (F.site i) (F.site j) ≤ F.r j - F.l i

/-- The far side of each retained interval bounds distance to v, on
whichever side of v the retained occurrence originally lay. -/
structure Placed (F : Face V) (v : V) (lv rv : ℝ) : Prop where
  valid : lv ≤ rv
  first : dist v (F.site 0) ≤ rv - F.l 0
  last : dist v (F.site F.n) ≤ F.l F.n - lv
  side : ∀ i ≤ F.n, dist (F.site i) v ≤ rv - F.l i ∨ dist (F.site i) v ≤ F.r i - lv

/-- The singleton just outside one end has coordinate l₀ - L. -/
structure Exterior (F : Face V) (C : V → Prop) (v : V) (rv L : ℝ) (u : V) : Prop where
  outside : ¬ C u
  outer : ∀ i ≤ F.n, dist u (F.site i) ≤ F.r i - (F.l 0 - L)
  rep : dist u v ≤ rv - (F.l 0 - L)

/-- Every retained pair with a strict violation contributes a threshold. -/
def Registered (F : Face V) (cuts : Finset ℝ) : Prop :=
  ∀ i j, i < j → j ≤ F.n → dist (F.site i) (F.site j) < F.l j - F.r i →
    max (F.r j - F.l i)
      ((dist (F.site i) (F.site j) + min (F.r i - F.l i) (F.r j - F.l j)/2) /
        (713/1000)) ∈ cuts

def PairCondition (F : Face V) (s : ℝ) : Prop :=
  ∀ i j, i < j → j ≤ F.n → F.r j - F.l i < s →
    dist (F.site i) (F.site j) + min (F.r i - F.l i) (F.r j - F.l j)/2 < (713/1000)*s →
    F.l j - F.r i ≤ dist (F.site i) (F.site j)

/-- Statement of the deferred one-arm estimate, with u the exterior
singleton. Only retained indices inside the run enter the pair test.
Labels are defined on sites and are therefore shared by repeated copies. -/
def OneArm (V : Type*) [PseudoMetricSpace V] : Prop :=
  ∀ (F : Face V) (u : V) (s L A : ℝ) (b : V → ℝ),
    0 < s → 0 ≤ L → Ordered F →
    (∀ i ≤ F.n, dist u (F.site i) ≤ F.r i - (F.l 0 - L)) →
    PairCondition F s → b u = 0 → (∀ i, 0 ≤ b i) → (∀ i, b i ≤ dist i u) →
    (∀ i j, b j < dist i j → b i ≤ dist i j) → F.l 0 - L ≤ A →
    (∀ i ≤ F.n, A < F.l i → F.r i < A + s/2 → A + s ≤ F.r i + b (F.site i)) →
    s^2/8 ≤ F.armArea L (A + s/2)

variable {F : Face V} {cuts : Finset ℝ} {C : V → Prop} {s L R lv rv E : ℝ}
  {v x u : V} {b : V → ℝ}

theorem Registered.pairs (h : Registered F cuts) (gap : ∀ X ∈ cuts, s ≤ X) :
    PairCondition F s := by
  intro i j hij hj
  exact deferred_gap gap (h i j hij hj)

theorem Ordered.rev (h : Ordered F) : Ordered F.rev := by
  constructor
  · simp [Face.rev, h.last]
  · simp [Face.rev, h.first]
  · intro i hi
    exact neg_le_neg (h.valid _ (Nat.sub_le _ _))
  · intro i j hij hj
    exact neg_le_neg (h.right _ _ (Nat.sub_le_sub_left hij F.n) (Nat.sub_le _ _))
  · intro i j hij hj
    exact neg_le_neg (h.left _ _ (Nat.sub_le_sub_left hij F.n) (Nat.sub_le _ _))
  · intro i j hij hj
    simp only [Face.rev, neg_sub_neg, dist_comm (F.site (F.n - i))]
    exact h.outer _ _ (Nat.sub_le_sub_left hij F.n) (Nat.sub_le _ _)

theorem Placed.rev (h : Placed F v lv rv) (ord : Ordered F) :
    Placed F.rev v (-rv) (-lv) := by
  constructor
  · exact neg_le_neg h.valid
  · simpa only [Face.rev, Nat.sub_zero, ord.last, neg_sub_neg] using h.last
  · simpa only [Face.rev, Nat.sub_self, ord.first, neg_sub_neg] using h.first
  · intro i hi
    simp only [Face.rev, neg_sub_neg]
    exact (h.side _ (Nat.sub_le _ _)).symm

theorem PairCondition.rev (h : PairCondition F s) : PairCondition F.rev s := by
  intro i j hij hj
  change j ≤ F.n at hj
  simp only [Face.rev, neg_sub_neg]
  rw [dist_comm, min_comm]
  exact h (F.n - j) (F.n - i) (by omega) (Nat.sub_le _ _)

private theorem rev_cap (p r Y : ℝ) :
    min (-p) (-Y) - -r = r - max p Y := by
  rcases le_total p Y with h | h
  · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
    ring
  · rw [max_eq_left h, min_eq_left (neg_le_neg h)]
    ring

/-- Reflection turns a prefix into a suffix. For each strip the two
ways of slicing differ by the change in a triangle at its endpoints.
Those triangles telescope, and both boundary widths vanish. -/
theorem Ordered.rev_before (h : Ordered F) (Y : ℝ) :
    F.rev.before (-Y) = area (fun i => max (F.l i) Y) F.r F.n := by
  let D := fun i => max (F.r i - max (F.l i) Y) 0 ^ 2 / 2
  have hz (i : ℕ) (hi : F.r i = F.l i) : D i = 0 := by
    dsimp only [D]
    rw [max_eq_right (sub_nonpos.mpr (hi.le.trans (le_max_left _ _)))]
    norm_num
  have hD : (∑ i ∈ Finset.range F.n, (D (i+1) - D i)) = 0 := by
    rw [Finset.sum_range_sub D, hz _ h.last, hz _ h.first, sub_zero]
  rw [← add_zero (area _ _ F.n), ← hD]
  unfold Face.before area
  rw [← Finset.sum_add_distrib]
  simp only [Face.rev, Nat.sub_self, h.first]
  refine Finset.sum_nbij' (fun i => F.n - 1 - i) (fun i => F.n - 1 - i)
    ?_ ?_ ?_ ?_ ?_
  · simp only [Finset.mem_range]
    intros; omega
  · simp only [Finset.mem_range]
    intros; omega
  · simp only [Finset.mem_range]
    intros; omega
  · simp only [Finset.mem_range]
    intros; omega
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have hm : -F.l (F.n - (i+1)) ≤ -F.l 0 :=
      neg_le_neg (h.left _ _ (Nat.zero_le _) (Nat.sub_le _ _))
    rw [← min_assoc, min_eq_left hm]
    simp only [strip, rev_cap, D]
    rw [show F.n - 1 - i + 1 = F.n - i by omega,
      show F.n - (i+1) = F.n - 1 - i by omega]
    ring

/-- Choose the largest left coordinate among possible far anchors.
An exterior singleton always qualifies. The upper distance bounds to v
suffice to classify the other anchors, even when v is no longer retained. -/
private theorem far_anchor (ord : Ordered F) (place : Placed F v lv rv)
    (ext : Exterior F C v rv L u) (labels : MergeLabels C x s b)
    (hW : rv - lv + 2 * dist x v < 3*s/2) :
    ∃ (A : ℝ) (i : V), F.l 0 - L ≤ A ∧ s ≤ dist i x ∧ dist i v ≤ rv - A ∧
      dist i (F.site F.n) ≤ F.l F.n - A ∧
      ∀ k ≤ F.n, A < F.l k → F.r k < A + s/2 → A + s ≤ F.r k + b (F.site k) := by
  classical
  let I := (Finset.range (F.n+1)).filter fun j =>
    s ≤ dist (F.site j) x ∧ dist (F.site j) v ≤ rv - F.l j
  let S := insert (F.l 0 - L) (I.image F.l)
  have h0 : F.l 0 - L ∈ S := Finset.mem_insert_self _ _
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image S id ⟨_, h0⟩
  change ∀ a ∈ S, a ≤ A at hmax
  have witness : ∃ i : V, s ≤ dist i x ∧ dist i v ≤ rv - A ∧
      dist i (F.site F.n) ≤ F.l F.n - A ∧
      ∀ k ≤ F.n, A < F.l k → dist i (F.site k) ≤ F.r k - A := by
    rcases Finset.mem_insert.mp hA with e | hmem
    · rw [e]
      have hu := (labels.exterior u ext.outside).1
      rw [dist_comm x u] at hu
      exact ⟨u, hu, ext.rep, by rw [← ord.last]; exact ext.outer F.n le_rfl,
        fun k hk _ => ext.outer k hk⟩
    · obtain ⟨j, hj, e⟩ := Finset.mem_image.mp hmem
      obtain ⟨hjr, hjfar, hjv⟩ := Finset.mem_filter.mp hj
      have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hjr)
      rw [← e]
      refine ⟨F.site j, hjfar, hjv, ?_, ?_⟩
      · rw [← ord.last]
        exact ord.outer j F.n hjn le_rfl
      · intro k hk hjk
        have hjk' : j ≤ k := by
          by_contra! hkj
          exact (not_le_of_gt hjk) (ord.left k j hkj.le hjn)
        exact ord.outer j k hjk' hk
  obtain ⟨i, hfar, hv, hn, hkspan⟩ := witness
  refine ⟨A, i, hmax _ h0, hfar, hv, hn, ?_⟩
  intro k hk hl hr
  apply arm_label labels hfar _ (hkspan k hk hl)
  by_contra! hfar'
  rw [dist_comm x (F.site k)] at hfar'
  rcases place.side k hk with hleft | hright
  · have hkI : k ∈ I := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), hfar', hleft⟩
    exact (not_le_of_gt hl) (hmax _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem F.l hkI)))
  · have hi := dist_triangle i v x
    have hj := dist_triangle (F.site k) v x
    rw [dist_comm v x] at hi hj
    linarith only [hi, hj, hfar, hv, hfar', hright, hr, hW]

/-- The one-sided estimate, after removing the exterior gap and charging
the triangle cut off at the far end. The bound on Z also controls the
overlap of the two estimates. -/
private theorem arm_from_one (one : OneArm V) (ord : Ordered F)
    (place : Placed F v lv rv) (hL : 0 ≤ L)
    (ext : Exterior F C v rv L u) (labels : MergeLabels C x s b)
    (hs : 0 < s) (pairs : PairCondition F s)
    (hW : rv - lv + 2 * dist x v < 3*s/2) :
    ∃ Z : ℝ, Z ≤ rv + dist x v - s/2 ∧
      Z - F.l F.n ≤ (rv - lv + 2 * dist x v - s)/2 ∧
      s^2/8 ≤ F.before Z + L^2/2 + max (Z - F.l F.n) 0 ^ 2 / 2 := by
  obtain ⟨A, i, hA, hfar, hv, hn, hnear⟩ := far_anchor ord place ext labels hW
  refine ⟨A+s/2, ?_, arm_truncation hfar hv hn place.last, ?_⟩
  · have h := dist_triangle i v x
    rw [dist_comm v x] at h
    linarith only [h, hfar, hv]
  · obtain ⟨_, hz, hb⟩ := labels.exterior u ext.outside
    have ha := one F u s L A b hs hL ord ext.outer pairs hz labels.nonneg hb
      labels.propagate hA hnear
    have hgap : strip (F.l 0 - L) (F.l 0) (min (F.l 0) (A+s/2)) ≤ L^2/2 := by
      have he : F.l 0 - L ≤ F.l 0 := by linarith
      apply (strip_mono he (min_le_left _ _)).trans
      rw [strip_eq he le_rfl]
      linarith
    unfold Face.armArea at ha
    linarith only [ha, hgap]

/-- Reflection supplies the second arm unless its end is already heavy.
For a missing heavy end an arbitrary sufficiently large cutoff Y makes
the corresponding loss zero. -/
theorem ordered_two_arms (one : OneArm V) (ord : Ordered F)
    (place : Placed F v lv rv) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (left : ∃ u, Exterior F C v rv L u)
    (right : s/2 ≤ R ∨ ∃ u, Exterior F.rev C v (-lv) R u)
    (hE : 4 * area F.l F.r F.n ≤ E)
    (labels : MergeLabels C x s b) (hs : 0 < s)
    (pairs : PairCondition F s)
    (hW : rv - lv + 2 * dist x v < 3*s/2) :
    s^2 ≤ armEnergy E L R s + 2 * max (rv - lv + 2 * dist x v - s) 0 ^ 2 := by
  obtain ⟨u, hu⟩ := left
  obtain ⟨Z, hZ, hloss, hleft⟩ := arm_from_one one ord place hL hu labels hs pairs hW
  have hl : ∀ i < F.n, F.l i ≤ F.l (i+1) :=
    fun i hi => ord.left _ _ (Nat.le_succ i) hi
  let W := rv - lv + 2 * dist x v
  rcases right with heavy | ⟨u', hu'⟩
  · let Y := max (F.l 0 - (W-s)/2) (Z - (W-s))
    have hr : F.l 0 - Y ≤ (W-s)/2 := by
      unfold Y
      linarith only [le_max_left (F.l 0 - (W-s)/2) (Z - (W-s))]
    have hgap : Z - Y ≤ W-s := by
      unfold Y
      linarith only [le_max_right (F.l 0 - (W-s)/2) (Z - (W-s))]
    exact two_arms hl hE hloss hr hgap (Or.inr hleft) (Or.inl heavy)
  · have hW' : -lv - -rv + 2 * dist x v < 3*s/2 := by
      rw [neg_sub_neg]
      exact hW
    obtain ⟨Z', hZ', hr, hright⟩ :=
      arm_from_one one ord.rev (place.rev ord) hR hu' labels hs pairs.rev hW'
    have hgap : Z - -Z' ≤ W-s := by
      unfold W
      linarith only [hZ, hZ']
    have he : F.rev.l F.rev.n = -F.l 0 := by simp [Face.rev, ord.first]
    have he' : Z' - F.rev.l F.rev.n = F.l 0 - -Z' := by rw [he]; ring
    rw [he', neg_sub_neg] at hr
    rw [he'] at hright
    have hrw := ord.rev_before (-Z')
    rw [neg_neg] at hrw
    rw [hrw] at hright
    exact two_arms hl hE hloss hr hgap (Or.inr hleft) (Or.inr hright)

end

end OrdinalMST.Window
