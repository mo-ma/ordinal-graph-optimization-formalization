import OrdinalMST.Core.Labels
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-!
# Source certificates for the refined general bound

The cuts are the thresholds of the finitely many remaining violations.
The two-arm estimate applies up to and including the first such threshold,
since its hypotheses exclude only *strictly smaller* cuts.

This file separates the consequences of the two one-sided window estimates
from their geometric proof. The scalar argument uses unscaled distances, so
there is no division by the merge price or by a displacement.
-/

namespace OrdinalMST

noncomputable section

/-- The run energy together with the two clipped ends, called J in the paper. -/
def armEnergy (E L R s : ℝ) : ℝ :=
  E + 2 * min L (s / 2) ^ 2 + 2 * min R (s / 2) ^ 2

theorem armEnergy_mono {E L R s t : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hs : 0 ≤ s) (hst : s ≤ t) :
    armEnergy E L R s ≤ armEnergy E L R t := by
  have hm (a : ℝ) (ha : 0 ≤ a) : min a (s/2) ^ 2 ≤ min a (t/2) ^ 2 :=
    pow_le_pow_left₀ (le_min ha (by linarith))
      (min_le_min le_rfl (by linarith)) 2
  unfold armEnergy
  linarith only [hm L hL, hm R hR]

/-- Stop at the first threshold above the current height, or the price
itself if that is smaller. This also covers an empty set of cuts. -/
theorem exhausted_gap (cuts : Finset ℝ) {g h : ℝ}
    (exhaust : ∀ X ∈ cuts, h < X) (hhg : h < g) :
    ∃ s : ℝ, h < s ∧ s ≤ g ∧ ∀ X ∈ cuts, s ≤ X := by
  let S := insert g cuts
  have hg : g ∈ S := Finset.mem_insert_self _ _
  have hS : S.Nonempty := ⟨g, hg⟩
  refine ⟨S.min' hS, ?_, S.min'_le g hg, ?_⟩
  · rcases Finset.mem_insert.mp (S.min'_mem hS) with heq | hmem
    · exact heq.symm ▸ hhg
    · exact exhaust _ hmem
  · exact fun X hx => S.min'_le X (Finset.mem_insert_of_mem hx)

/-- Loss from truncating one arm at the opposite end. The same statement
applies to the reflected coordinates of the other arm. -/
theorem arm_truncation {V : Type*} [PseudoMetricSpace V] {x v i m : V}
    {s A e lv rv : ℝ} (hi : s ≤ dist i x) (hiv : dist i v ≤ rv - A)
    (him : dist i m ≤ e - A) (hvm : dist v m ≤ e - lv) :
    A + s/2 - e ≤ (rv - lv + 2 * dist x v - s) / 2 := by
  have hv := dist_triangle i v x
  have hm := dist_triangle i m v
  rw [dist_comm v x] at hv
  rw [dist_comm m v] at hm
  linarith only [hi, hiv, him, hvm, hv, hm]

/-- The two end losses and the overlap fit in one interval of length at
most the excess of the effective width over the test height. -/
theorem arm_loss_sum {Z Y u₀ u₁ W s : ℝ}
    (hL : Z - u₁ ≤ (W - s) / 2) (hR : u₀ - Y ≤ (W - s) / 2)
    (hgap : Z - Y ≤ W - s) :
    max (Z - u₁) 0 + max (u₀ - Y) 0 + max (min u₁ Z - max u₀ Y) 0 ≤ max (W - s) 0 := by
  rcases le_total (min u₁ Z - max u₀ Y) 0 with h | h
  · rw [max_eq_right h]
    have h₁ : max (Z - u₁) 0 ≤ max (W - s) 0 / 2 := by
      apply max_le <;> linarith only [hL, le_max_left (W - s) 0, le_max_right (W - s) 0]
    have h₂ : max (u₀ - Y) 0 ≤ max (W - s) 0 / 2 := by
      apply max_le <;> linarith only [hR, le_max_left (W - s) 0, le_max_right (W - s) 0]
    linarith only [h₁, h₂]
  · rw [max_eq_left h]
    have h₁ : max (Z - u₁) 0 + min u₁ Z = Z := by
      rcases le_total u₁ Z with h' | h'
      · rw [min_eq_left h', max_eq_left (sub_nonneg.mpr h')]
        linarith
      · rw [min_eq_right h', max_eq_right (sub_nonpos.mpr h'), zero_add]
    have h₂ : max (u₀ - Y) 0 + Y = max u₀ Y := by
      rcases le_total u₀ Y with h' | h'
      · rw [max_eq_right h', max_eq_right (sub_nonpos.mpr h'), zero_add]
      · rw [max_eq_left h', max_eq_left (sub_nonneg.mpr h'), sub_add_cancel]
    linarith only [hgap, h₁, h₂, le_max_left (W - s) 0]

/-- A heavy end covers the entire charge. At a lighter end the one-sided
area estimate pays it, after accounting for the exterior gap and clipping. -/
private theorem arm_charge {s w A loss : ℝ} (hA : 0 ≤ A)
    (h : s/2 ≤ w ∨ s^2/8 ≤ A + w^2/2 + loss^2/2) :
    s^2/2 ≤ 4*A + 2*min w (s/2)^2 + 2*loss^2 := by
  rcases le_total (s/2) w with hw | hw
  · rw [min_eq_right hw]
    linarith only [hA, sq_nonneg loss]
  · rw [min_eq_left hw]
    rcases h with h | h
    · rw [le_antisymm hw h]
      linarith only [hA, sq_nonneg loss]
    · linarith only [h]

/-- The two-arm inequality from the two one-sided area estimates. Here
A and B count windows inside the run, and area is the total empty area.
A missing end uses the heavy-end alternative with zero windows and loss. -/
theorem sharp_two {s W E L R area A B l r o : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (left : s/2 ≤ L ∨ s^2/8 ≤ A + L^2/2 + l^2/2)
    (right : s/2 ≤ R ∨ s^2/8 ≤ B + R^2/2 + r^2/2)
    (overlap : A + B ≤ area + o^2/2) (harea : 4*area ≤ E)
    (hl : 0 ≤ l) (hr : 0 ≤ r) (ho : 0 ≤ o)
    (loss : l + r + o ≤ max (W - s) 0) :
    s^2 ≤ armEnergy E L R s + 2*(max (W - s) 0)^2 := by
  have hsq := pow_le_pow_left₀ (add_nonneg (add_nonneg hl hr) ho) loss 2
  unfold armEnergy
  linarith only [arm_charge hA left, arm_charge hB right, overlap, harea, hsq,
    mul_nonneg hl hr, mul_nonneg hl ho, mul_nonneg hr ho]

/-- The algebraic part of the source argument. If displacement and width
consume too much of a test interval, a second estimate centered at the
representative suffices. The rational slack avoids a square root bound. -/
theorem source_square {E L R σ w s : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hσ : 0 ≤ σ) (hw : 0 ≤ w)
    (budget : (118/100)*σ + (1426/1000)*w < s)
    (first : w + 2*σ < 3*s/2 →
      s^2 ≤ armEnergy E L R s + 2*(max (w + 2*σ - s) 0)^2)
    (second : 0 < σ → w < σ → σ^2 ≤ armEnergy E L R σ) :
    s^2 ≤ armEnergy E L R s + (118/100)^2*σ^2 := by
  by_cases small : w + 2*σ < 3*s/2
  · have hmax : max (w + 2*σ - s) 0 ≤ (82/100) * σ := by
      apply max_le <;> linarith only [budget, hw, hσ]
    have hsq := pow_le_pow_left₀ (le_max_right _ 0) hmax 2
    linarith only [first small, hsq, sq_nonneg σ]
  · have hs : 0 < s := by linarith only [hσ, hw, budget]
    have hbig : (68/100)*s < σ := by linarith only [hs, budget, small]
    have hσs : σ ≤ s := by linarith only [hσ, hw, budget]
    have hσpos : 0 < σ := by linarith only [hs, hbig]
    have hwidth : w < σ := by linarith only [hbig, hs, budget]
    have hsq := pow_le_pow_left₀ (by linarith only [hs] : 0 ≤ (68/100)*s) hbig.le 2
    linarith only [armEnergy_mono (E := E) hL hR hσ hσs, second hσpos hwidth,
      hsq, sq_nonneg s]

namespace Window

/-- Empty windows starting in [p,q] and ending by t occupy the difference
of two triangles. On the segment from lᵢ to lᵢ₊₁ the right cutoff is
rᵢ₊₁, since both lists of endpoints are nondecreasing. -/
def strip (p q t : ℝ) : ℝ :=
  (max (t - p) 0)^2 / 2 - (max (t - q) 0)^2 / 2

theorem strip_nonneg {p q : ℝ} (hpq : p ≤ q) (t : ℝ) : 0 ≤ strip p q t := by
  have h : max (t - q) 0 ≤ max (t - p) 0 :=
    max_le_max (sub_le_sub_left hpq t) le_rfl
  unfold strip
  linarith only [pow_le_pow_left₀ (le_max_right _ _) h 2]

theorem strip_eq {p q t : ℝ} (hpq : p ≤ q) (hqt : q ≤ t) :
    strip p q t = (q - p)*t + (p^2 - q^2)/2 := by
  unfold strip
  rw [max_eq_left (sub_nonneg.mpr (hpq.trans hqt)), max_eq_left (sub_nonneg.mpr hqt)]
  ring

theorem strip_mono {p q t u : ℝ} (hpq : p ≤ q) (htu : t ≤ u) :
    strip p q t ≤ strip p q u := by
  have small (a b : ℝ) (hab : a ≤ b) (hbq : b ≤ q) : strip p q a ≤ strip p q b := by
    have h : max (a - p) 0 ≤ max (b - p) 0 :=
      max_le_max (by linarith only [hab]) le_rfl
    unfold strip
    rw [max_eq_right (sub_nonpos.mpr (hab.trans hbq)), max_eq_right (sub_nonpos.mpr hbq)]
    linarith only [pow_le_pow_left₀ (le_max_right _ _) h 2]
  have large (a b : ℝ) (hab : a ≤ b) (hqa : q ≤ a) : strip p q a ≤ strip p q b := by
    rw [strip_eq hpq hqa, strip_eq hpq (hqa.trans hab)]
    linarith only [mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr hpq)]
  rcases le_total q t with hqt | htq
  · exact large _ _ htu hqt
  rcases le_total u q with huq | hqu
  · exact small _ _ htu huq
  exact (small t q htq le_rfl).trans (large q u hqu le_rfl)

private theorem split_strip (p q t Y : ℝ) :
    strip (min p Y) (min q Y) t + strip (max p Y) (max q Y) t = strip p q t := by
  have hs (x : ℝ) :
      max (t - min x Y) 0 ^ 2 + max (t - max x Y) 0 ^ 2 =
        max (t - x) 0 ^ 2 + max (t - Y) 0 ^ 2 := by
    rcases le_total x Y with hx | hx
    · rw [min_eq_left hx, max_eq_right hx]
    · rw [min_eq_right hx, max_eq_left hx, add_comm]
  unfold strip
  linarith only [hs p, hs q]

/-- Count the part with right endpoint ≤ Z and the part with left
endpoint ≥ Y. Only windows wholly inside [Y,Z] can count twice. -/
theorem strip_overlap {p q : ℝ} (hpq : p ≤ q) (t Z Y : ℝ) :
    strip p q (min t Z) + strip (max p Y) (max q Y) t ≤
      strip p q t + strip (max p Y) (max q Y) Z := by
  have h₁ := strip_mono (min_le_min hpq (le_refl Y)) (min_le_left t Z)
  have h₂ := strip_mono (max_le_max hpq (le_refl Y)) (min_le_right t Z)
  linarith only [h₁, h₂, split_strip p q t Y, split_strip p q (min t Z) Y]

/-- n steps on a run with occurrences numbered from zero through n. -/
def area (l r : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, strip (l i) (l (i+1)) (r (i+1))

/-- This form agrees with the rectangle formula used for shortenings. -/
theorem area_eq_sum {l r : ℕ → ℝ} {n : ℕ}
    (hl : ∀ i < n, l i ≤ l (i+1)) (hlr : ∀ i < n, l (i+1) ≤ r (i+1)) :
    area l r n = ∑ i ∈ Finset.range n,
      ((l (i+1) - l i)*r (i+1) + (l i ^ 2 - l (i+1) ^ 2)/2) := by
  exact Finset.sum_congr rfl (fun i hi =>
    strip_eq (hl i (Finset.mem_range.mp hi)) (hlr i (Finset.mem_range.mp hi)))

theorem area_nonneg {l : ℕ → ℝ} (r : ℕ → ℝ) {n : ℕ}
    (hl : ∀ i < n, l i ≤ l (i+1)) : 0 ≤ area l r n := by
  exact Finset.sum_nonneg fun i hi => strip_nonneg (hl i (Finset.mem_range.mp hi)) _

private theorem area_flat (l : ℕ → ℝ) (n : ℕ) (Z : ℝ) :
    area l (fun _ => Z) n = max (Z - l 0) 0 ^ 2 / 2 - max (Z - l n) 0 ^ 2 / 2 := by
  exact Finset.sum_range_sub' (fun i => max (Z - l i) 0 ^ 2 / 2) n

theorem area_overlap {l : ℕ → ℝ} (r : ℕ → ℝ) {n : ℕ}
    (hl : ∀ i < n, l i ≤ l (i+1)) (Z Y : ℝ) :
    area l (fun i => min (r i) Z) n + area (fun i => max (l i) Y) r n ≤
      area l r n + max (Z - max (l 0) Y) 0 ^ 2 / 2 := by
  have h : area l (fun i => min (r i) Z) n + area (fun i => max (l i) Y) r n ≤
      area l r n + area (fun i => max (l i) Y) (fun _ => Z) n := by
    unfold area
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i hi =>
      strip_overlap (hl i (Finset.mem_range.mp hi)) (r (i+1)) Z Y
  rw [area_flat] at h
  linarith only [h, sq_nonneg (max (Z - max (l n) Y) 0)]

/-- Combine the one-sided estimates at cutoffs Z and Y. The one-sided
hypotheses allow the exterior triangle and the lost triangle at the far
end. All overlap and energy accounting is proved here. -/
theorem two_arms {s W E L R Z Y : ℝ} {l r : ℕ → ℝ} {n : ℕ}
    (hl : ∀ i < n, l i ≤ l (i+1))
    (hE : 4*area l r n ≤ E)
    (hL : Z - l n ≤ (W - s) / 2) (hR : l 0 - Y ≤ (W - s) / 2)
    (hgap : Z - Y ≤ W - s)
    (left : s/2 ≤ L ∨ s^2/8 ≤ area l (fun i => min (r i) (min (l n) Z)) n +
      L^2/2 + max (Z - l n) 0 ^ 2 / 2)
    (right : s/2 ≤ R ∨ s^2/8 ≤ area (fun i => max (l i) Y) r n +
      R^2/2 + max (l 0 - Y) 0 ^ 2 / 2) :
    s^2 ≤ armEnergy E L R s + 2*(max (W - s) 0)^2 := by
  have hmr : ∀ i < n, max (l i) Y ≤ max (l (i+1)) Y :=
    fun i hi => max_le_max (hl i hi) le_rfl
  exact sharp_two (area_nonneg _ hl) (area_nonneg _ hmr) left right
    (area_overlap r hl (min (l n) Z) Y) hE
    (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (arm_loss_sum hL hR hgap)

end Window

/-- A run whose remaining violation thresholds all reach s satisfies the
pair condition used by the deferred one-arm estimate at that scale. -/
theorem deferred_gap {cuts : Finset ℝ} {s li ri lj rj d : ℝ}
    (hcuts : ∀ X ∈ cuts, s ≤ X)
    (registered : d < lj - ri →
      max (rj - li) ((d + min (ri - li) (rj - lj)/2) / (713/1000)) ∈ cuts)
    (span : rj - li < s)
    (price : d + min (ri - li) (rj - lj)/2 < (713/1000)*s) :
    lj - ri ≤ d := by
  by_contra! violation
  have h := hcuts _ (registered violation)
  exact (not_lt_of_ge h) (max_lt span (by linarith only [price]))

variable {V : Type*} [PseudoMetricSpace V] {C : V → Prop}

/-- A retained site strictly inside the arm and near the source satisfies
the last label condition of the one-sided estimate. -/
theorem arm_label {x i k : V} {s A r : ℝ} {b : V → ℝ}
    (labels : MergeLabels C x s b)
    (hfar : s ≤ dist i x) (hnear : dist x k < s)
    (hspan : dist i k ≤ r - A) :
    A + s ≤ r + b k := by
  have h := dist_triangle i k x
  rw [dist_comm k x] at h
  linarith only [hfar, hspan, h, labels.near k hnear]

/-- Price certification for a representative after all eligible
shortenings have been exhausted. The two geometric inputs are the
height maximality rule and the two-arm estimate for available sources.
Both applications of the latter use the same run and the same cuts. -/
theorem sharp_source {x v : V} {g h E L R H w : ℝ} {b : V → ℝ}
    (cuts : Finset ℝ) (labels : MergeLabels C x g b)
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hw : 0 ≤ w) (hσH : dist x v ≤ H)
    (budget : (118/100)*dist x v + (1426/1000)*w ≤ h)
    (maximal : ∀ ⦃s : ℝ⦄, 0 ≤ s →
      s^2 - 2*min L (s/2)^2 - 2*min R (s/2)^2 ≤ E + (118/100)^2 * H^2 → s ≤ h)
    (exhaust : ∀ X ∈ cuts, h < X)
    (arms : ∀ (y : V) (s : ℝ) (c : V → ℝ), MergeLabels C y s c → 0 < s → s ≤ g →
      (∀ X ∈ cuts, s ≤ X) → w + 2*dist y v < 3*s/2 →
      s^2 ≤ armEnergy E L R s + 2*(max (w + 2*dist y v - s) 0)^2) :
    g ≤ h := by
  by_contra! hhg
  obtain ⟨s, hhs, hsg, gap⟩ := exhausted_gap cuts exhaust hhg
  have hσ : 0 ≤ dist x v := dist_nonneg
  have headroom := budget.trans_lt hhs
  have hs : 0 < s := by linarith only [headroom, hw, hσ]
  have hσs : dist x v < s := by linarith only [headroom, hw, hσ]
  have bound : s^2 ≤ armEnergy E L R s + (118/100)^2*(dist x v)^2 := by
    refine source_square hL hR hσ hw headroom ?_ ?_
    · exact arms x s _ (labels.cap hs.le hsg) hs hsg gap
    · intro hpos hwidth
      have hσg := hσs.trans_le hsg
      have hback := arms v (dist x v) _ (labels.move v hσg) hpos hσg.le
        (fun X hx => hσs.le.trans (gap X hx))
        (by rw [dist_self]; linarith only [hpos, hwidth])
      rw [dist_self, mul_zero, add_zero, max_eq_right (sub_nonpos.mpr hwidth.le)] at hback
      linarith only [hback]
  apply (not_le_of_gt hhs)
  apply maximal hs.le
  unfold armEnergy at bound
  linarith only [bound, pow_le_pow_left₀ hσ hσH 2]

end

end OrdinalMST
