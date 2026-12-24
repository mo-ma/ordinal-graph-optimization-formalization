import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Order.Compact

/-!
# An ordinal 7/4 bound for 0-decisive voting

Lean 4.19.0 with mathlib v4.19.0. This file has no local imports.

Main result near the end of this file
* `OrdinalVote.zero_decisive` gives one lottery for each ordinal profile.
* `OrdinalVote.peer_selection` gives the uniform peer result.
* `OrdinalVote.metric_min_cut` compares the expected singleton cut to every cut.

The proof establishes existence and distortion. It does not formalize a
polynomial running time, a bit budget or the optional sampling results.

The main analytic result is `OrdinalVote.no_bad`. The benchmark can vary by
scenario. A single normalization of the mean cost suffices. The rational
potential `area` replaces integration and a finite rank induction proves
the needed rectangle bounds. The minimax argument then removes all
dependence of the lottery on the hidden pseudometric.
-/

/-! Finite probability spaces, allowing atoms of mass zero. -/
set_option autoImplicit false

noncomputable section
namespace OrdinalVote
structure Mean (I : Type) [Fintype I] where
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1

namespace Mean
variable {I J : Type} [Fintype I] [Fintype J]
def avg (P : Mean I) (f : I → ℝ) := ∑ i, P.w i * f i
instance : CoeFun (Mean I) (fun _ => (I → ℝ) → ℝ) := ⟨avg⟩
variable (P : Mean I) (Q : Mean J)
theorem const (c : ℝ) : P (fun _ => c) = c := by
  simp [avg, ← Finset.sum_mul, P.total]
theorem add (f g : I → ℝ) : P (fun i => f i + g i) = P f + P g := by
  simp [avg, mul_add, Finset.sum_add_distrib]
theorem sub (f g : I → ℝ) : P (fun i => f i - g i) = P f - P g := by
  simp [avg, mul_sub, Finset.sum_sub_distrib]
theorem scale (a : ℝ) (f : I → ℝ) : P (fun i => a * f i) = a * P f := by
  simp only [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
theorem times (f : I → ℝ) (a : ℝ) : P (fun i => f i * a) = P f * a := by
  simp only [avg, Finset.sum_mul, mul_assoc]
theorem div (f : I → ℝ) (a : ℝ) : P (fun i => f i / a) = P f / a := by
  simp only [div_eq_mul_inv, times]
theorem mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : P f ≤ P g :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (P.nn i)
theorem lower {f : I → ℝ} {a : ℝ} (h : ∀ i, a ≤ f i) : a ≤ P f :=
  (P.const a).symm.le.trans (P.mono h)
theorem upper {f : I → ℝ} {a : ℝ} (h : ∀ i, f i ≤ a) : P f ≤ a :=
  (P.mono h).trans (P.const a).le
theorem swap (f : I → J → ℝ) :
    P (fun i => Q (f i)) = Q (fun j => P (fun i => f i j)) := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
theorem pos_atom {f : I → ℝ} (h : 0 < P f) : ∃ i, 0 < P.w i ∧ 0 < f i := by
  by_contra! hn
  refine (not_le_of_gt h) (Finset.sum_nonpos fun i _ => ?_)
  rcases (P.nn i).eq_or_lt with he|he
  · simp [← he]
  · exact mul_nonpos_of_nonneg_of_nonpos he.le (hn i he)
theorem strict {f g : I → ℝ} (h : ∀ i, f i ≤ g i) {i : I}
    (hw : 0 < P.w i) (hi : f i < g i) : P f < P g :=
  Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j) (P.nn j))
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi hw⟩
include P in
theorem nonempty : Nonempty I := by
  have h : 0 < P (fun _ => 1) := by rw [const]; norm_num
  exact ⟨(P.pos_atom h).choose⟩
end Mean

theorem argmin {I : Type} [Fintype I] [Nonempty I] (f : I → ℝ) :
    ∃ x, ∀ i, f x ≤ f i := by
  obtain ⟨x, _, hx⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨x, fun i => hx i (Finset.mem_univ i)⟩
end OrdinalVote
end

/-! A scenario is a candidate pseudometric together with an arbitrary benchmark.
The inequalities compare *averages* across scenarios. The benchmark need not
minimize cost in its own scenario, and individual costs need not be positive. -/
namespace OrdinalVote
def NoBad : Prop :=
  ∀ {I C S : Type} [Fintype I] [Fintype C] [Fintype S]
    (P : Mean I) (E : Mean S) (f : I → C) (rank : I → C → ℕ)
    (d : S → C → C → ℝ) (z : S → C),
    (∀ s j k, 0 ≤ d s j k) →
    (∀ s j k, d s j k = d s k j) →
    (∀ s j, d s j j = 0) →
    (∀ s i j k, d s i j ≤ d s i k + d s k j) →
    (∀ s i j k, rank i j ≤ rank i k → d s (f i) j ≤ d s (f i) k) →
    E (fun s => P (fun i => d s (f i) (z s))) = 1 →
    (∀ j, 7/4 ≤ E (fun s => P (fun i => d s (f i) j))) → False
end OrdinalVote

/-!
# A finite substitute for integration in the 7/4 argument

All statements concern real numbers. The potential below has increments
bounded by left rectangles. Telescoping on any finite sequence of ranks
therefore gives the area estimate used in the voting proof.

The potential uses a rational lower estimate up to 3/4 and a quadratic
continuation thereafter. The continuation may decrease past 2r, which
does not affect its upper increment bound. The chord is only needed up to 2r.
-/

namespace OrdinalVote

noncomputable def score (r p x : ℝ) : ℝ :=
  if x ≤ 3/4 then 2*p / (2*p - 3/4 + x) else max (2*r-x) 0 / (2*r-3/4)

theorem score_of_le {r p x : ℝ} (hx : x ≤ 3/4) :
    score r p x = 2*p / (2*p - 3/4 + x) := if_pos hx

theorem score_of_ge {r p x : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p) (hx : 3/4 ≤ x) :
    score r p x = max (2*r-x) 0 / (2*r-3/4) := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [score_of_le (le_refl _), max_eq_left (by linarith : 0 ≤ 2*r-3/4), sub_add_cancel,
        div_self (by linarith : 2*p ≠ 0), div_self (by linarith : 2*r-3/4 ≠ 0)]
  · exact if_neg (not_le.mpr h)

theorem score_nonneg {r p x : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p) (hx : 0 ≤ x) :
    0 ≤ score r p x := by
  rcases le_total x (3/4) with h | h
  · rw [score_of_le h]
    exact div_nonneg (by linarith) (by linarith)
  · rw [score_of_ge hr hp h]
    exact div_nonneg (le_max_right _ _) (by linarith)

theorem score_le_two {r p x : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p) (hx : 0 ≤ x) :
    score r p x ≤ 2 := by
  rcases le_total x (3/4) with h | h
  · rw [score_of_le h]
    exact (div_le_iff₀ (by linarith : 0 < 2*p-3/4+x)).mpr (by linarith)
  · rw [score_of_ge hr hp h]
    apply (div_le_iff₀ (by linarith : 0 < 2*r-3/4)).mpr
    exact max_le (by linarith) (by linarith)

private theorem score_first {r p x : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p)
    (hx : 0 ≤ x) (h : x ≤ 3/4) : 1 ≤ score r p x := by
  rw [score_of_le h]
  exact (le_div_iff₀ (by linarith : 0 < 2*p-3/4+x)).mpr (by linarith)

theorem score_antitone {r p x y : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p)
    (hx : 0 ≤ x) (hxy : x ≤ y) : score r p y ≤ score r p x := by
  rcases le_total x (3/4) with h | h
  · rcases le_total y (3/4) with k | k
    · rw [score_of_le k, score_of_le h]
      apply (div_le_div_iff₀ (by linarith : 0 < 2*p-3/4+y)
        (by linarith : 0 < 2*p-3/4+x)).mpr
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · refine le_trans ?_ (score_first hr hp hx h)
      rw [score_of_ge hr hp k]
      apply (div_le_iff₀ (by linarith : 0 < 2*r-3/4)).mpr
      exact max_le (by linarith) (by linarith)
  · rw [score_of_ge hr hp (h.trans hxy), score_of_ge hr hp h]
    exact div_le_div_of_nonneg_right
      (max_le_max (by linarith) (le_refl _)) (by linarith)

theorem score_radius {r p : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p) :
    score r p r = r / (2*r-3/4) := by
  rw [score_of_ge hr hp hr, max_eq_left (by linarith : 0 ≤ 2*r-r)]
  ring

theorem score_deficit {r p x : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p) (hx : 0 ≤ x) :
    max (1 - score r p x / (r/(2*r-3/4))) 0 ≤ (max (x-r) 0)/r := by
  have hr0 : 0 < r := by linarith
  have hT : 0 < 2*r-3/4 := by linarith
  have hlow : (r - max (x-r) 0)/(2*r-3/4) ≤ score r p x := by
    rcases le_total x r with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, ← score_radius hr hp]
      exact score_antitone hr hp hx h
    · rw [max_eq_left (sub_nonneg.mpr h), score_of_ge hr hp (hr.trans h)]
      rw [show r - (x-r) = 2*r-x by ring]
      exact div_le_div_of_nonneg_right (le_max_left _ _) hT.le
  have h := div_le_div_of_nonneg_right hlow (div_pos hr0 hT).le
  have hid : (r - max (x-r) 0)/(2*r-3/4)/(r/(2*r-3/4)) = 1 - max (x-r) 0/r := by
    rw [div_div_div_cancel_right₀ hT.ne', sub_div, div_self hr0.ne']
  rw [hid] at h
  exact max_le (by linarith only [h]) (div_nonneg (le_max_right _ _) hr0.le)

/-! ## The rational potential and its increment bound -/

private noncomputable def den (d x : ℝ) : ℝ := 6*d^2 + 6*d*x + x^2

private theorem den_pos {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) : 0 < den d x := by
  unfold den
  positivity

private noncomputable def ratio (d x : ℝ) : ℝ := (6*d + 3*x) / den d x

private noncomputable def early (p x : ℝ) : ℝ := 2*p * ratio (2*p-3/4) x * x

private noncomputable def tail (T x : ℝ) : ℝ := x - x^2/(2*T)

noncomputable def area (r p x : ℝ) : ℝ :=
  if x ≤ 3/4 then early p x else early p (3/4) + tail (2*r-3/4) (x-3/4)

theorem area_zero (r p : ℝ) : area r p 0 = 0 := by
  rw [area, if_pos (by norm_num : (0:ℝ) ≤ 3/4), early, mul_zero]

private theorem ratio_antitone {d x y : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ratio d y ≤ ratio d x := by
  unfold ratio
  apply (div_le_div_iff₀ (den_pos hd (hx.trans hxy)) (den_pos hd hx)).mpr
  have hy := hx.trans hxy
  have hyx := sub_nonneg.mpr hxy
  have h : 0 ≤ (y-x) * (18*d^2 + 6*d*(x+y) + 3*x*y) := by positivity
  unfold den
  linarith only [h]

private theorem ratio_step {d x y : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ratio d y * y - ratio d x * x ≤ (y-x)/(d+x) := by
  have hy := hx.trans hxy
  have hyx := sub_nonneg.mpr hxy
  have hxD := den_pos hd hx
  have hyD := den_pos hd hy
  have hx' : 0 < d+x := by positivity
  apply sub_nonneg.mp
  have hid : (y-x)/(d+x) - (ratio d y * y - ratio d x * x) =
      (y-x) * (x^2*y^2 + 6*d*(y-x)*(3*d^2 + d*(y + 2*x) + x*y)) /
        ((d+x)*den d x*den d y) := by
    unfold ratio
    field_simp [hxD.ne', hyD.ne', hx'.ne']
    unfold den
    ring
  rw [hid]
  exact div_nonneg (by positivity) (mul_pos (mul_pos hx' hxD) hyD).le

private theorem early_step {p x y : ℝ} (hp : 3/4 ≤ p) (hx : 0 ≤ x) (hxy : x ≤ y) :
    early p y - early p x ≤ 2*p / (2*p-3/4+x) * (y-x) := by
  have h := ratio_step (by linarith : 0 < 2*p-3/4) hx hxy
  have h' := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 2*p)
  unfold early
  convert h' using 1 <;> ring

private theorem tail_step {T x y : ℝ} (ht : 0 < T) :
    tail T y - tail T x ≤ (T-x)/T * (y-x) := by
  apply sub_nonneg.mp
  have hid : (T-x)/T * (y-x) - (tail T y - tail T x) = (y-x)^2 / (2*T) := by
    unfold tail
    field_simp [ht.ne']
    ring
  rw [hid]
  positivity

/-- Each left rectangle dominates the increment of the potential. -/
theorem area_step {r p x y : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p) (hx : 0 ≤ x)
    (hxy : x ≤ y) : area r p y - area r p x ≤ score r p x * (y-x) := by
  have hT : 0 < 2*r-3/4 := by linarith
  by_cases h : x ≤ 3/4
  · by_cases k : y ≤ 3/4
    · simp only [area, score, if_pos k, if_pos h]
      exact early_step (hr.trans hp) hx hxy
    · have he := early_step (hr.trans hp) hx h
      rw [← score_of_le (r := r) h] at he
      have ht : tail (2*r-3/4) (y-3/4) ≤ y-3/4 :=
        sub_le_self _ (div_nonneg (sq_nonneg _) (by linarith))
      have hs := mul_le_mul_of_nonneg_right (score_first hr hp hx h)
        (by linarith : 0 ≤ y-3/4)
      simp only [area, if_neg k, if_pos h]
      linarith only [he, ht, hs]
  · have k : ¬y ≤ 3/4 := by linarith
    have ht := tail_step (x := x-3/4) (y := y-3/4) hT
    rw [show 2*r-3/4-(x-3/4) = 2*r-x by ring,
        show y-3/4-(x-3/4) = y-x by ring] at ht
    have hs := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left (2*r-x) 0) hT.le) (sub_nonneg.mpr hxy)
    simp only [area, score, if_neg k, if_neg h]
    linarith only [ht, hs]

/-! ## A strict lower bound with a common slope -/

/-- A sum-of-squares identity after clearing the positive denominator. -/
private theorem slope_lower {p m : ℝ} (hp : 3/4 ≤ p) (hm : 0 < m) (hm' : m ≤ 3/4)
    (hc : 0 ≤ p+m-2*(3/4)) :
    (4-(p+m-2*(3/4)))/3 < 2*p * ratio (2*p-3/4) m := by
  let c := p+m-2*(3/4)
  let A := 2*p-3/4+m/2
  have hc' : 0 ≤ c := hc
  have hn := sub_nonneg.mpr hm'
  have hpos : 0 < c*(A-3/2)^2 + 2*(c-25*m/64)^2 + (173/6144)*m^2 +
      (3/4-m)*m*c/12 := by positivity
  unfold ratio
  rw [← mul_div_assoc (2*p)]
  apply (lt_div_iff₀ (den_pos (by linarith : 0 < 2*p-3/4) hm.le)).mpr
  unfold den
  dsimp [c, A] at hpos
  linarith only [hpos]

/-- Below the bend compare average slopes. Above it the loss is at most
m / 3 times the displacement from the bend. -/
private theorem early_chord {r u m θ : ℝ} (hr : 3/4 ≤ r) (hu : 0 ≤ u)
    (hm : 0 < m) (hm' : m ≤ 3/4) (hθ : 1/4 ≤ θ) :
    (1 + (1-(r-3/4))/3)*m - θ * max (m-3/4+u) 0 < early (r+u) m := by
  have hp : 3/4 ≤ r+u := by linarith
  unfold early
  rcases le_total 0 (m-3/4+u) with h | h
  · rw [max_eq_left h]
    have hline := slope_lower hp hm hm' (by linarith)
    have hpen := mul_le_mul_of_nonneg_right (by linarith : m/3 ≤ θ) h
    linarith only [mul_lt_mul_of_pos_right hline hm, hpen]
  · rw [max_eq_right h, mul_zero, sub_zero]
    have hk : m ≤ 3/4-u := by linarith
    have hline := slope_lower hp (hm.trans_le hk) (by linarith) (by linarith)
    have hmono := ratio_antitone (by linarith : 0 < 2*(r+u)-3/4) hm.le hk
    apply mul_lt_mul_of_pos_right _ hm
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hmono (by linarith : 0 ≤ 2*(r+u)))
    linarith only [hline]

private theorem theta_ge {r s : ℝ} (hr : 3/4 ≤ r) (hr1 : r ≤ 1) (hs : r ≤ s) :
    1/4 ≤ (1-(r-3/4))/3 + (s-3/4)/(2*(2*r-3/4)) := by
  exact le_add_of_le_of_nonneg (by linarith) (div_nonneg (by linarith) (by linarith))

theorem chord_strict {r u m s : ℝ} (hr : 3/4 ≤ r) (hr1 : r ≤ 1) (hu : 0 ≤ u)
    (hm : 0 < m) (hms : m ≤ s) (hs : r ≤ s) (hs2 : s ≤ 2*r) :
    (1 + (1-(r-3/4))/3)*m -
      ((1-(r-3/4))/3 + (s-3/4)/(2*(2*r-3/4))) * max (m-3/4+u) 0 <
        area r (r+u) m := by
  let β := (1-(r-3/4))/3
  let θ := β + (s-3/4)/(2*(2*r-3/4))
  have hθ : 1/4 ≤ θ := theta_ge hr hr1 hs
  by_cases h : m ≤ 3/4
  · rw [area, if_pos h]
    exact early_chord hr hu hm h hθ
  · have hT : 0 < 2*r-3/4 := sub_pos.mpr ((not_le.mp h).trans_le (hms.trans hs2))
    have hline := early_chord hr hu (by norm_num : (0:ℝ) < 3/4) (le_refl _) hθ
    rw [sub_self, zero_add, max_eq_left hu] at hline
    have ht : (m-3/4)^2 / (2*(2*r-3/4)) ≤ (θ-β)*(m-3/4) := by
      dsimp [θ]
      rw [add_sub_cancel_left, div_mul_eq_mul_div, sq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
    change (1+β)*(3/4) - θ*u < early (r+u) (3/4) at hline
    change (1+β)*m - θ*max (m-3/4+u) 0 < area r (r+u) m
    rw [area, if_neg h, max_eq_left (by linarith : 0 ≤ m-3/4+u), tail]
    linarith only [hline, ht]

theorem chord {r u m s : ℝ} (hr : 3/4 ≤ r) (hr1 : r ≤ 1) (hu : 0 ≤ u)
    (hm : 0 ≤ m) (hms : m ≤ s) (hs : r ≤ s) (hs2 : s ≤ 2*r) :
    (1 + (1-(r-3/4))/3)*m -
      ((1-(r-3/4))/3 + (s-3/4)/(2*(2*r-3/4))) * max (m-3/4+u) 0 ≤
        area r (r+u) m := by
  rcases hm.eq_or_lt with h | h
  · subst m
    rw [area_zero, mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (le_trans (by norm_num) (theta_ge hr hr1 hs))
      (le_max_right _ _))
  · exact (chord_strict hr hr1 hu h hms hs hs2).le

end OrdinalVote

namespace OrdinalVote
noncomputable def X {I C : Type} [Fintype I] (P : Mean I) (f : I → C)
    (R : C → ℝ) (o : C) (m : I → C → ℝ) (j : C) :=
  R j - 3/4 + P (fun i => m i j - area (R o) (R (f i)) (m i j))
end OrdinalVote

/-!
# Pointwise estimates for the transfer argument

These statements concern one row and one metric at a time. They make no
assumption that a voter ranks a candidate with zero votes as a favorite.
-/

namespace OrdinalVote

/-- Inequality (10). The variables `ds` and `dj` are the radii of the reference
column and the comparison column. The order implications are explicit. -/
theorem forward_point {qz qj lam dj ds ts tj : ℝ}
    (hz : 0 ≤ qz) (h1 : qz ≤ 1) (hq : 0 ≤ qj) (hl : lam ≤ ds)
    (hn : 0 ≤ lam) (hd : 0 ≤ dj) (ht : 0 ≤ tj) (hts : ts ≤ ds)
    (hzt : 0 < qz → ts = 0) (hjt : 0 < qj → ts ≤ dj)
    (htj : 0 < tj → qz ≤ qj) (htd : tj ≤ dj) :
    max (qz*lam - (dj-tj)) 0 ≤
      qz*max (lam-dj) 0 + qj*((ds-ts) - max (ds-dj) 0) := by
  have hleft := mul_nonneg hz (le_max_right (lam-dj) (0 : ℝ))
  have hright : 0 ≤ qj*((ds-ts) - max (ds-dj) 0) := by
    rcases hq.eq_or_lt with hzero | hpos
    · rw [← hzero, zero_mul]
    · apply mul_nonneg hq
      apply sub_nonneg.mpr
      exact max_le (by linarith [hjt hpos]) (by linarith)
  apply max_le _ (add_nonneg hleft hright)
  rcases hz.eq_or_lt with hzero | hpos
  · have hzlam := mul_le_mul_of_nonneg_right hzero.ge hn
    linarith only [htd, hzlam, hleft, hright, zero_mul lam]
  rcases ht.eq_or_lt with heq | hposj
  · have hmul := mul_le_mul_of_nonneg_left (le_max_left (lam-dj) (0 : ℝ)) hz
    have hdisc := mul_le_mul_of_nonneg_right h1 hd
    linarith only [hmul, hdisc, heq, hright]
  · have hs := hzt hpos
    have hgap : 0 ≤ (ds-ts) - max (ds-dj) 0 := by
      apply sub_nonneg.mpr
      exact max_le (by linarith) (by linarith)
    have hcover : lam ≤ max (lam-dj) 0 + ((ds-ts) - max (ds-dj) 0) := by
      rcases le_total 0 (ds-dj) with h | h
      · rw [max_eq_left h]
        linarith only [hs, le_max_left (lam-dj) (0 : ℝ)]
      · rw [max_eq_right h]
        linarith only [hs, hl, le_max_right (lam-dj) (0 : ℝ)]
    linarith only [htd, mul_le_mul_of_nonneg_left hcover hz,
      mul_le_mul_of_nonneg_right (htj hposj) hgap]

private theorem max_shift {a b r : ℝ} (hab : a ≤ b) :
    0 ≤ max (r-a) 0 - max (r-b) 0 ∧
      max (r-a) 0 - max (r-b) 0 ≤ b-a := by
  have h₁ := le_max_left (r-a) (0 : ℝ)
  have h₂ := le_max_right (r-a) (0 : ℝ)
  have h₃ := le_max_left (r-b) (0 : ℝ)
  have h₄ := le_max_right (r-b) (0 : ℝ)
  constructor
  · exact sub_nonneg.mpr (max_le (by linarith) h₂)
  · apply sub_le_iff_le_add.mpr
    exact max_le (by linarith) (by linarith)

/-- The function used for (11) is nondecreasing and 2-Lipschitz for every
admissible score. This one-sided form combines both properties. -/
theorem reverse_point {x S g r e : ℝ} (hg : 0 ≤ g) (hg2 : g ≤ 2)
    (he : 0 ≤ e) (hx : x ≤ S+e) :
    x + (1-g)*max (r-x) 0 ≤ S + (1-g)*max (r-S) 0 + 2*e := by
  rcases le_total x S with h | h
  · obtain ⟨h₀, h₁⟩ := max_shift (r := r) h
    linarith only [h₁, he, mul_nonneg hg h₀]
  · obtain ⟨h₀, h₁⟩ := max_shift (r := r) h
    linarith only [h₁, hx, mul_le_mul_of_nonneg_right hg2 h₀]

/-- The row score stays below the line used to bound the column average. -/
theorem score_bound {r p x L : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p) (hx : 0 ≤ x)
    (hl : 2*r ≤ L) (hlx : x ≤ L) (hu : L ≤ 2*p + x) :
    (if x ≤ 3/4 then 2*p / (2*p-3/4+x) else max (2*r-x) 0 / (2*r-3/4)) ≤
    (L-x)/(L-3/4) := by
  have hL : 0 < L-3/4 := by linarith
  split
  next h =>
    apply (div_le_div_iff₀ (by linarith : 0 < 2*p-3/4+x) hL).mpr
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)]
  next h =>
    apply (div_le_div_iff₀ (by linarith : 0 < 2*r-3/4) hL).mpr
    rcases le_total 0 (2*r-x) with hpos | hneg
    · rw [max_eq_left hpos]
      have hx' : 3/4 ≤ x := le_of_not_ge h
      linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hx')]
    · rw [max_eq_right hneg, zero_mul]
      exact mul_nonneg (sub_nonneg.mpr hlx) (by linarith)

end OrdinalVote

/-!
# Integrating ranks by finite induction

An increment of the rational potential is bounded by the mean increment of a
piecewise-linear function in each scenario. This proves both row estimates
directly, without enumerating permutations or taking limits. The ranks need
only preserve the order of the row, so gaps and equal ranks are allowed.
-/

namespace OrdinalVote

/-- A scalar estimate for one rank interval, split at the comparison radius. -/
private theorem split_step {φ g z j x y d : ℝ} (hxy : x ≤ y)
    (hz : x < y → g ≤ z) (hj : d < y → g ≤ j) :
    g*(y-x) ≤
      (φ*y + max (z-φ) 0 * min y d + max (j-φ) 0 * max (y-d) 0) -
      (φ*x + max (z-φ) 0 * min x d + max (j-φ) 0 * max (x-d) 0) := by
  rcases hxy.eq_or_lt with heq | h
  · rw [heq, sub_self, mul_zero, sub_self]
  have h₁ : g-φ ≤ max (z-φ) 0 :=
    (sub_le_sub_right (hz h) φ).trans (le_max_left _ _)
  rcases le_or_gt y d with hyd | hyd
  · have hxd := hxy.trans hyd
    rw [min_eq_left hyd, min_eq_left hxd, max_eq_right (sub_nonpos.mpr hyd),
      max_eq_right (sub_nonpos.mpr hxd)]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hxy)]
  have h₂ : g-φ ≤ max (j-φ) 0 :=
    (sub_le_sub_right (hj hyd) φ).trans (le_max_left _ _)
  rw [min_eq_right hyd.le, max_eq_left (sub_nonneg.mpr hyd.le)]
  rcases le_total x d with hxd | hxd
  · rw [min_eq_left hxd, max_eq_right (sub_nonpos.mpr hxd)]
    linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hxd),
      mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hyd.le)]
  · rw [min_eq_right hxd, max_eq_left (sub_nonneg.mpr hxd)]
    linarith only [mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hxy)]

/-- A single induction for both upper bounds. A strict jump in a scenario
places every candidate with a smaller value at or before the predecessor. -/
private theorem row_bound {C S : Type} [Fintype C] [Fintype S]
    (E : Mean S) (rank : C → ℕ) (t : S → C → ℝ) (o : C)
    (ht0 : ∀ s j, 0 ≤ t s j)
    (horder : ∀ s j k, rank j ≤ rank k → t s j ≤ t s k)
    (ho : ∀ s, t s o = 0) {r p : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p)
    (B : S → ℝ → ℝ) (h0 : ∀ s, B s 0 = 0)
    (hstep : ∀ (s : S) (k j : C), t s k ≤ t s j →
      (∀ a, t s a < t s j →
        score r p (E fun w => t w k) ≤ score r p (E fun w => t w a)) →
      score r p (E fun w => t w k) * (t s j - t s k) ≤ B s (t s j) - B s (t s k))
    (j : C) : area r p (E fun s => t s j) ≤ E (fun s => B s (t s j)) := by
  have hm : ∀ j, 0 ≤ E (fun s => t s j) := fun j => E.lower (fun s => ht0 s j)
  have hmono : ∀ j k, rank j ≤ rank k → E (fun s => t s j) ≤ E (fun s => t s k) :=
    fun j k h => E.mono (fun s => horder s j k h)
  induction j using (measure rank).wf.induction with
  | h j ih =>
    by_cases hjo : rank j ≤ rank o
    · have hz : ∀ s, t s j = 0 := fun s =>
        le_antisymm ((horder s j o hjo).trans_eq (ho s)) (ht0 s j)
      simp only [hz, h0, E.const, area_zero, le_refl]
    let prev := Finset.univ.filter (fun a => rank a < rank j)
    have hprev : prev.Nonempty :=
      ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge hjo⟩⟩
    obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image prev rank hprev
    have hkj : rank k < rank j := (Finset.mem_filter.mp hk).2
    have hprevBound := ih k hkj
    have hpoint : ∀ s, score r p (E fun w => t w k) * (t s j - t s k) ≤
        B s (t s j) - B s (t s k) := by
      intro s
      apply hstep s k j (horder s k j hkj.le)
      intro a ha
      have haj : rank a < rank j := Nat.lt_of_not_ge fun h =>
        (not_le_of_gt ha) (horder s j a h)
      have hak := hmax a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haj⟩)
      exact score_antitone hr hp (hm a) (hmono a k hak)
    have hinc := E.mono hpoint
    rw [E.scale, E.sub, E.sub] at hinc
    have harea := area_step hr hp (hm k) (hmono k j hkj.le)
    linarith only [hprevBound, hinc, harea]

/-- The area is covered by a rectangle with the score of the scenario optimum. -/
theorem row_area {C S : Type} [Fintype C] [Fintype S]
    (E : Mean S) (rank : C → ℕ) (t : S → C → ℝ) (z : S → C) (o : C)
    (ht0 : ∀ s j, 0 ≤ t s j)
    (horder : ∀ s j k, rank j ≤ rank k → t s j ≤ t s k)
    (hz : ∀ s, t s (z s) = 0) (ho : ∀ s, t s o = 0)
    {r p : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p) (j : C) :
    area r p (E fun s => t s j) ≤
      E (fun s => score r p (E fun a => t a (z s)) * t s j) := by
  apply row_bound E rank t o ht0 horder ho hr hp
    (fun s x => score r p (E fun a => t a (z s)) * x) (fun _ => mul_zero _) _ j
  intro s k l hkl hbefore
  rw [← mul_sub]
  rcases hkl.eq_or_lt with h | h
  · rw [h, sub_self, mul_zero, mul_zero]
  · have hz' : t s (z s) < t s l := by rw [hz]; exact (ht0 s k).trans_lt h
    exact mul_le_mul_of_nonneg_right (hbefore (z s) hz') (sub_nonneg.mpr hkl)

private theorem split_end {x d R z j φ : ℝ} (hR : x ≤ R) :
    φ*x + max (z-φ) 0 * min x d + max (j-φ) 0 * max (x-d) 0 ≤
      φ*x + (R-max (R-d) 0) * max (z-φ) 0 + max (R-d) 0 * max (j-φ) 0 := by
  have hmin : min x d ≤ R-max (R-d) 0 := by
    rcases le_total R d with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), sub_zero]
      exact (min_le_left _ _).trans hR
    · rw [max_eq_left (sub_nonneg.mpr h), sub_sub_cancel]
      exact min_le_right _ _
  have hmax : max (x-d) 0 ≤ max (R-d) 0 :=
    max_le_max (sub_le_sub_right hR d) (le_refl _)
  linarith only [mul_le_mul_of_nonneg_left hmin (le_max_right (z-φ) 0),
    mul_le_mul_of_nonneg_left hmax (le_max_right (j-φ) 0)]

/-- The sharper split bound allows both the comparison column and the
splitting point to depend on the scenario. -/
theorem row_split {C S : Type} [Fintype C] [Fintype S]
    (E : Mean S) (rank : C → ℕ) (t : S → C → ℝ) (z : S → C) (o : C)
    (ht0 : ∀ s j, 0 ≤ t s j)
    (horder : ∀ s j k, rank j ≤ rank k → t s j ≤ t s k)
    (hz : ∀ s, t s (z s) = 0) (ho : ∀ s, t s o = 0)
    {r p : ℝ} (hr : 3/4 ≤ r) (hp : r ≤ p) (j : C)
    (J : S → C) (b R : S → ℝ) (hb : ∀ s, t s (J s) ≤ b s)
    (hR : ∀ s, t s j ≤ R s) :
    area r p (E fun s => t s j) ≤
      E (fun s => r/(2*r-3/4) * t s j +
        (R s - max (R s - b s) 0) * max (score r p (E fun a => t a (z s)) - r/(2*r-3/4)) 0 +
        max (R s - b s) 0 * max (score r p (E fun a => t a (J s)) - r/(2*r-3/4)) 0) := by
  let φ := r/(2*r-3/4)
  let g := fun k => score r p (E fun a => t a k)
  let B := fun s x => φ*x + max (g (z s) - φ) 0 * min x (b s) +
    max (g (J s) - φ) 0 * max (x-b s) 0
  have h0 : ∀ s, B s 0 = 0 := by
    intro s
    have hd := (ht0 s (J s)).trans (hb s)
    simp only [B, min_eq_left hd, max_eq_right (sub_nonpos.mpr hd), mul_zero, add_zero]
  refine le_trans (row_bound E rank t o ht0 horder ho hr hp B h0 ?_ j)
    (E.mono fun s => split_end (hR s))
  intro s k l hkl hbefore
  apply split_step hkl
  · intro h
    apply hbefore (z s)
    rw [hz]
    exact (ht0 s k).trans_lt h
  · intro h
    exact hbefore (J s) ((hb s).trans_lt h)

end OrdinalVote

/-! Keeping the original voters as rows allows candidates with no supporters. -/
noncomputable section
namespace OrdinalVote

structure Bad (I C S : Type) [Fintype I] [Fintype C] [Fintype S] where
  P : Mean I
  E : Mean S
  f : I → C
  rank : I → C → ℕ
  d : S → C → C → ℝ
  z : S → C
  nn : ∀ s j k, 0 ≤ d s j k
  sym : ∀ s j k, d s j k = d s k j
  diag : ∀ s j, d s j j = 0
  tri : ∀ s i j k, d s i j ≤ d s i k + d s k j
  ord : ∀ s i j k, rank i j ≤ rank i k → d s (f i) j ≤ d s (f i) k
  norm : E (fun s => P (fun i => d s (f i) (z s))) = 1
  bad : ∀ j, 7/4 ≤ E (fun s => P (fun i => d s (f i) j))
  o : C
  best : ∀ j, E (fun s => d s o (z s)) ≤ E (fun s => d s j (z s))

namespace Bad
variable {I C S : Type} [Fintype I] [Fintype C] [Fintype S]
variable (B : Bad I C S)

def rad (s : S) (j : C) := B.d s j (B.z s)
def R (j : C) := B.E fun s => B.rad s j
def r := B.R B.o
def phi := B.r / (2*B.r-3/4)
def t (s : S) (i : I) (j : C) := max (B.d s (B.f i) j - B.rad s (B.f i)) 0
def m (i : I) (j : C) := B.E fun s => B.t s i j
def slack (s : S) (i : I) (j : C) :=
  B.rad s (B.f i) + B.rad s j - B.d s (B.f i) j
def D (s : S) (i : I) (j : C) := B.rad s j - B.t s i j
def g (i : I) (j : C) := score B.r (B.R (B.f i)) (B.m i j)
def q (i : I) (j : C) := max (1 - B.g i j / B.phi) 0
def Q (j : C) := B.P fun i => B.q i j

theorem rad_nn (s : S) (j : C) : 0 ≤ B.rad s j := B.nn _ _ _
theorem t_nn (s : S) (i : I) (j : C) : 0 ≤ B.t s i j := le_max_right _ _
theorem t_le (s : S) (i : I) (j : C) : B.t s i j ≤ B.rad s j := by
  apply max_le _ (B.rad_nn s j)
  unfold rad
  linarith only [B.tri s (B.f i) j (B.z s), B.sym s j (B.z s)]
theorem t_ord (s : S) (i : I) (j k : C) (h : B.rank i j ≤ B.rank i k) :
    B.t s i j ≤ B.t s i k :=
  max_le_max (sub_le_sub_right (B.ord s i j k h) _) le_rfl
theorem t_z (s : S) (i : I) : B.t s i (B.z s) = 0 := by simp [t, rad]
theorem t_f (s : S) (i : I) : B.t s i (B.f i) = 0 := by
  unfold t
  rw [B.diag, max_eq_right (by linarith [B.rad_nn s (B.f i)])]
theorem m_nn (i : I) (j : C) : 0 ≤ B.m i j := B.E.lower fun s => B.t_nn s i j
theorem m_le (i : I) (j : C) : B.m i j ≤ B.R j := B.E.mono fun s => B.t_le s i j
theorem m_ord (i : I) (j k : C) (h : B.rank i j ≤ B.rank i k) :
    B.m i j ≤ B.m i k := B.E.mono fun s => B.t_ord s i j k h
theorem mean_R : B.P (fun i => B.R (B.f i)) = 1 := by
  rw [← B.norm, B.E.swap B.P (fun s i => B.d s (B.f i) (B.z s))]
  rfl
theorem mean_m (j : C) : 3/4 ≤ B.P (fun i => B.m i j) := by
  have h := B.E.mono (f := fun s => B.P (fun i => B.d s (B.f i) j - B.rad s (B.f i)))
    (g := fun s => B.P (fun i => B.t s i j)) fun s =>
      B.P.mono fun i => le_max_left _ _
  rw [B.E.swap B.P (fun s i => B.t s i j)] at h
  simp only [Mean.sub] at h
  unfold m
  unfold rad at h
  linarith only [h, B.bad j, B.norm]
theorem minR (j : C) : B.r ≤ B.R j := B.best j
theorem hr : 3/4 ≤ B.r := (B.mean_m B.o).trans (B.P.upper fun i => B.m_le i B.o)
theorem r1 : B.r ≤ 1 := (B.P.lower fun i => B.minR (B.f i)).trans B.mean_R.le
theorem rp : 0 < B.r := by linarith [B.hr]
theorem pp : 0 < B.phi := div_pos B.rp (by linarith [B.hr])
theorem p1 : B.phi ≤ 1 := by
  exact (div_le_iff₀ (by linarith [B.hr] : 0 < 2*B.r-3/4)).mpr (by linarith [B.hr])

theorem D_nn (s : S) (i : I) (j : C) : 0 ≤ B.D s i j := sub_nonneg.mpr (B.t_le s i j)
theorem D_le (s : S) (i : I) (j : C) : B.D s i j ≤ B.slack s i j := by
  unfold D slack t
  linarith only [le_max_left (B.d s (B.f i) j - B.rad s (B.f i)) (0 : ℝ)]
theorem mean_slack (j : C) :
    B.E (fun s => B.P (fun i => B.slack s i j)) ≤ B.R j - 3/4 := by
  simp only [slack, Mean.sub, Mean.add, Mean.const, R, rad]
  linarith only [B.norm, B.bad j]

theorem g_nn (i : I) (j : C) : 0 ≤ B.g i j :=
  score_nonneg B.hr (B.minR _) (B.m_nn i j)
theorem g_two (i : I) (j : C) : B.g i j ≤ 2 :=
  score_le_two B.hr (B.minR _) (B.m_nn i j)

theorem m_range (i k : I) (j : C) : B.m k j ≤ 2*B.R (B.f i) + B.m i j := by
  have h (s : S) : B.t s k j ≤ 2*B.rad s (B.f i) + B.t s i j := by
    apply max_le _ (add_nonneg (mul_nonneg (by norm_num) (B.rad_nn _ _)) (B.t_nn _ _ _))
    have hle : B.d s (B.f i) j - B.rad s (B.f i) ≤ B.t s i j := le_max_left _ _
    unfold rad at hle ⊢
    linarith only [hle, B.tri s (B.f k) j (B.f i), B.tri s (B.f k) (B.f i) (B.z s),
      B.sym s (B.z s) (B.f i)]
  have ha := B.E.mono h
  rw [Mean.add, Mean.scale] at ha
  exact ha

theorem mean_g (j : C) : B.P (fun i => B.g i j) ≤ 1 := by
  letI : Nonempty I := B.P.nonempty
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (fun i => B.m i j) Finset.univ_nonempty
  let L := max (2*B.r) (B.m k j)
  have hL : 2*B.r ≤ L := le_max_left _ _
  have hu (i : I) : L ≤ 2 * B.R (B.f i) + B.m i j :=
    max_le (by linarith only [B.minR (B.f i), B.m_nn i j]) (B.m_range i k j)
  have hf (i : I) : B.g i j ≤ (L - B.m i j) / (L - 3/4) :=
    score_bound B.hr (B.minR _) (B.m_nn i j) hL
      ((hk i (Finset.mem_univ i)).trans (le_max_right _ _)) (hu i)
  refine (B.P.mono hf).trans ?_
  rw [Mean.div, Mean.sub, Mean.const]
  exact (div_le_iff₀ (by linarith [B.hr] : 0 < L - 3/4)).mpr (by linarith [B.mean_m j])

end Bad
end OrdinalVote
end

/-! Each scenario chooses a comparison column to bound the area in the
reference column. The mass assigned to a row is its score deficit times
the selected length. Division by zero is handled explicitly. -/
noncomputable section
namespace OrdinalVote
namespace Bad
variable {I C S : Type} [Fintype I] [Fintype C] [Fintype S]
variable (B : Bad I C S)

theorem q_nn (i : I) (j : C) : 0 ≤ B.q i j := le_max_right _ _
theorem q_one (i : I) (j : C) : B.q i j ≤ 1 :=
  max_le (sub_le_self _ (div_nonneg (B.g_nn i j) B.pp.le)) zero_le_one
theorem Q_nn (j : C) : 0 ≤ B.Q j := B.P.lower fun i => B.q_nn i j
theorem q_bound (i : I) (j : C) : B.q i j ≤ (B.R j - B.r)/B.r := by
  apply (score_deficit B.hr (B.minR (B.f i)) (B.m_nn i j)).trans
  exact div_le_div_of_nonneg_right
    (max_le (sub_le_sub_right (B.m_le i j) _) (sub_nonneg.mpr (B.minR j))) B.rp.le

theorem q_ord (i : I) (j k : C) (h : B.rank i j ≤ B.rank i k) :
    B.q i j ≤ B.q i k := by
  have hg : B.g i k ≤ B.g i j :=
    score_antitone B.hr (B.minR _) (B.m_nn i j) (B.m_ord i j k h)
  exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right hg B.pp.le) _) le_rfl
theorem q_after (i : I) (j : C) (h : 0 < B.q i j) : B.rank i B.o ≤ B.rank i j := by
  by_contra! hrank
  have hq := B.q_ord i _ _ hrank.le
  have h0 := B.q_bound i B.o
  rw [show B.R B.o = B.r from rfl, sub_self, zero_div] at h0
  exact (not_le_of_gt h) (hq.trans h0)
theorem z_before (s : S) (i : I) (hz : 0 < B.q i (B.z s)) : B.t s i B.o = 0 := by
  have h := B.t_ord s i _ _ (B.q_after i _ hz)
  rw [B.t_z] at h
  exact le_antisymm h (B.t_nn _ _ _)
theorem q_follow (s : S) (i : I) (j : C) (ht : 0 < B.t s i j) :
    B.q i (B.z s) ≤ B.q i j := by
  apply B.q_ord
  by_contra! hh
  have hd := B.t_ord s i _ _ hh.le
  rw [B.t_z] at hd
  exact (not_le_of_gt ht) hd

def ell (s : S) (j : C) := max (B.rad s B.o - B.rad s j) 0
def penalty (s : S) (j : C) :=
  (B.rad s B.o - B.ell s j) * B.Q (B.z s) + B.ell s j * B.Q j
theorem ell_nn (s : S) (j : C) : 0 ≤ B.ell s j := le_max_right _ _
theorem ell_le (s : S) (j : C) : B.ell s j ≤ B.rad s B.o :=
  max_le (sub_le_self _ (B.rad_nn s j)) (B.rad_nn s _)
theorem penalty_nn (s : S) (j : C) : 0 ≤ B.penalty s j :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr (B.ell_le s j)) (B.Q_nn _))
    (mul_nonneg (B.ell_nn s j) (B.Q_nn j))
theorem penalty_o (s : S) : B.penalty s B.o = B.rad s B.o * B.Q (B.z s) := by
  simp [penalty, ell]
theorem exists_choice (s : S) : ∃ j, ∀ k, B.penalty s j ≤ B.penalty s k := by
  letI : Nonempty C := ⟨B.o⟩
  exact argmin (B.penalty s)
def pick (s : S) := Classical.choose (B.exists_choice s)
theorem pick_le (s : S) (j : C) : B.penalty s (B.pick s) ≤ B.penalty s j :=
  Classical.choose_spec (B.exists_choice s) j

def len (s : S) := B.penalty s (B.pick s) / B.Q (B.z s)
def mass (s : S) (i : I) := B.q i (B.z s) * B.len s
theorem len_nn (s : S) : 0 ≤ B.len s :=
  div_nonneg (B.penalty_nn _ _) (B.Q_nn _)
theorem len_le (s : S) : B.len s ≤ B.rad s B.o := by
  rcases (B.Q_nn (B.z s)).eq_or_lt with h|h
  · simpa [len, ← h] using B.rad_nn s B.o
  exact (div_le_iff₀ h).mpr ((B.pick_le s B.o).trans (B.penalty_o s).le)

theorem len_eq (s : S) : B.Q (B.z s) * B.len s = B.penalty s (B.pick s) := by
  rcases (B.Q_nn (B.z s)).eq_or_lt with h|h
  · have hle := (B.pick_le s B.o).trans (B.penalty_o s).le
    rw [← h, mul_zero] at hle
    rw [← h, zero_mul, le_antisymm hle (B.penalty_nn s (B.pick s))]
  exact mul_div_cancel₀ _ h.ne'
theorem mass_eq (s : S) : B.P (B.mass s) = B.penalty s (B.pick s) := by
  change B.P (fun i => B.q i (B.z s) * B.len s) = _
  rw [Mean.times]
  exact B.len_eq s
theorem mass_le (s : S) (i : I) : B.mass s i ≤ B.D s i B.o := by
  rcases (B.q_nn i (B.z s)).eq_or_lt with h|h
  · unfold mass
    rw [← h, zero_mul]
    exact B.D_nn _ _ _
  unfold D mass
  rw [B.z_before s i h, sub_zero]
  exact (mul_le_of_le_one_left (B.len_nn s) (B.q_one i _)).trans (B.len_le s)

theorem D_mean : B.E (fun s => B.P (fun i => B.D s i B.o)) ≤ B.r - 3/4 :=
  (B.E.mono (fun s => B.P.mono (fun i => B.D_le s i B.o))).trans (B.mean_slack _)

theorem bar_le : B.P (fun i => B.E (fun s => B.mass s i)) ≤ B.r - 3/4 := by
  rw [← B.E.swap B.P B.mass]
  exact (B.E.mono (fun s => B.P.mono (B.mass_le s))).trans B.D_mean

end Bad
end OrdinalVote
end

/-! The split bound on the column with least mean radius. -/

namespace OrdinalVote.Bad

variable {I C S : Type} [Fintype I] [Fintype C] [Fintype S]
variable (B : Bad I C S)

/-- The average score above the cutoff is controlled by the column score
bound and the mean shortfall below the cutoff. -/
private theorem high (j : C) :
    B.P (fun i => max (B.g i j - B.phi) 0) ≤ 1 - B.phi + B.phi * B.Q j := by
  have hpt : ∀ i, max (B.g i j - B.phi) 0 ≤ B.g i j - B.phi + B.phi * B.q i j := by
    intro i
    have hq : 1 - B.g i j / B.phi ≤ B.q i j := le_max_left _ _
    have hq0 : 0 ≤ B.q i j := le_max_right _ _
    have h := mul_le_mul_of_nonneg_left hq B.pp.le
    have hid : B.phi * (1 - B.g i j / B.phi) = B.phi - B.g i j := by
      field_simp [B.pp.ne']
    rw [hid] at h
    exact max_le (le_add_of_nonneg_right (mul_nonneg B.pp.le hq0))
      (by linarith only [h])
  refine (B.P.mono hpt).trans ?_
  rw [B.P.add, B.P.sub, B.P.const, B.P.scale]
  unfold Q
  linarith only [B.mean_g j]

/-- The comparison candidate may vary by scenario. Only its split cost,
expressed as the mean of A, is needed for the reference bound. -/
theorem reference (J : S → C) (A : S → I → ℝ)
    (he : ∀ s, B.P (A s) =
      (B.rad s B.o - max (B.rad s B.o - B.rad s (J s)) 0) * B.Q (B.z s) +
      max (B.rad s B.o - B.rad s (J s)) 0 * B.Q (J s)) :
    B.phi * (B.r - 3/4 - B.P (fun i => B.E (fun s => A s i))) ≤
      X B.P B.f B.R B.o B.m B.o := by
  let L := fun s => max (B.rad s B.o - B.rad s (J s)) 0
  let splitCost := fun s i => B.phi * B.t s i B.o +
      (B.rad s B.o - L s) * max (B.g i (B.z s) - B.phi) 0 +
      L s * max (B.g i (J s) - B.phi) 0

  have row (i : I) : area B.r (B.R (B.f i)) (B.m i B.o) ≤
      B.E (fun s => splitCost s i) :=
    row_split B.E (B.rank i) (fun s => B.t s i) B.z (B.f i)
      (fun s => B.t_nn s i) (fun s => B.t_ord s i)
      (fun s => B.t_z s i) (fun s => B.t_f s i)
      B.hr (B.minR (B.f i)) B.o J (fun s => B.rad s (J s)) (fun s => B.rad s B.o)
      (fun s => B.t_le s i (J s)) (fun s => B.t_le s i B.o)

  have splitMean (s : S) : B.P (splitCost s) ≤
      B.phi * B.P (fun i => B.t s i B.o) + (1-B.phi) * B.rad s B.o + B.phi * B.P (A s) := by
    have hL : 0 ≤ L s := le_max_right _ _
    have hR : 0 ≤ B.rad s B.o - L s :=
      sub_nonneg.mpr (max_le (sub_le_self _ (B.rad_nn s (J s))) (B.rad_nn s B.o))
    have hleft := mul_le_mul_of_nonneg_left (B.high (B.z s)) hR
    have hright := mul_le_mul_of_nonneg_left (B.high (J s)) hL
    dsimp [splitCost]
    rw [B.P.add, B.P.add, B.P.scale, B.P.scale, B.P.scale, he]
    dsimp [L] at hleft hright ⊢
    linarith only [hleft, hright]

  have havg : B.P (fun i => area B.r (B.R (B.f i)) (B.m i B.o)) ≤
      B.phi * B.P (fun i => B.m i B.o) + (1-B.phi) * B.r +
      B.phi * B.P (fun i => B.E (fun s => A s i)) := by
    refine (B.P.mono row).trans ?_
    rw [← B.E.swap B.P splitCost]
    refine (B.E.mono splitMean).trans ?_
    rw [B.E.add, B.E.add, B.E.scale, B.E.scale, B.E.scale,
        B.E.swap B.P (fun s i => B.t s i B.o), B.E.swap B.P A]
    exact le_rfl

  change _ ≤ B.r - 3/4 + B.P (fun i => B.m i B.o - area B.r (B.R (B.f i)) (B.m i B.o))
  rw [B.P.sub]
  linarith only [havg, mul_le_mul_of_nonneg_left (B.mean_m B.o) (sub_nonneg.mpr B.p1)]

end OrdinalVote.Bad

/-!
# Reversing the supported indices

The two indices exchanged here are voters drawn independently from the same
distribution. Their favorites may coincide. No row is needed for a candidate
who is nobody's favorite.
-/

noncomputable section
namespace OrdinalVote.Bad

variable {I C S : Type} [Fintype I] [Fintype C] [Fintype S]
variable (B : Bad I C S)

def delta (A : S → I → ℝ) (s : S) (i : I) (j : C) :=
  max (A s i - B.D s i j) 0

def W (A : S → I → ℝ) (i : I) :=
  B.E fun s => B.P fun k => B.delta A s i (B.f k)

def piAvg (E : Mean S) (A : S → I → ℝ) (i : I) :=
  E fun s => A s i

variable (A : S → I → ℝ)

theorem W_nn (i : I) : 0 ≤ B.W A i :=
  B.E.lower fun _ => B.P.lower fun _ => le_max_right _ _

/-- Swap the two voter averages before using the forward bound. -/
theorem W_bound
    (hfwd : ∀ j, B.E (fun s => B.P (fun i => B.delta A s i j)) ≤
      (B.r - 3/4)/B.r * (B.R j - B.r)) :
    B.P (B.W A) ≤ (B.r - 3/4)/B.r * (1 - B.r) := by
  have h := B.P.mono fun k => hfwd (B.f k)
  rw [B.P.scale, B.P.sub, B.mean_R, B.P.const,
    B.P.swap B.E (fun k s => B.P (fun i => B.delta A s i (B.f k)))] at h
  unfold W
  rw [B.P.swap B.E (fun i s => B.P (fun k => B.delta A s i (B.f k)))]
  exact (B.E.mono fun s => (B.P.swap B.P (fun i k => B.delta A s i (B.f k))).le).trans h

/-- Moving the positive part outside the scenario average can only decrease it. -/
theorem averaged_forward
    (hfwd : ∀ j, B.E (fun s => B.P (fun i => B.delta A s i j)) ≤
      (B.r - 3/4)/B.r * (B.R j - B.r)) (j : C) :
    B.P (fun i => max (piAvg B.E A i - (B.R j - B.m i j)) 0) ≤
      (B.r - 3/4)/B.r * (B.R j - B.r) := by
  refine le_trans ?_ (hfwd j)
  rw [B.E.swap B.P (fun s i => B.delta A s i j)]
  apply B.P.mono
  intro i
  refine max_le ?_ (B.E.lower fun _ => le_max_right _ _)
  have h := B.E.mono (f := fun s => A s i - B.D s i j)
    (g := fun s => B.delta A s i j) fun _ => le_max_left _ _
  unfold D at h
  rw [B.E.sub, B.E.sub] at h
  exact h

private theorem allocation_le (s : S) (i k : I) :
    A s i ≤ B.slack s k (B.f i) + B.delta A s i (B.f k) := by
  have h : B.slack s i (B.f k) = B.slack s k (B.f i) := by
    unfold slack
    rw [B.sym s (B.f i) (B.f k), add_comm (B.rad s (B.f i))]
  have h₁ := (B.D_le s i (B.f k)).trans_eq h
  have h₂ : A s i - B.D s i (B.f k) ≤ B.delta A s i (B.f k) := le_max_left _ _
  linarith only [h₁, h₂]

/-- The first part of (11) uses symmetry only. -/
theorem reverse1 (i : I) :
    piAvg B.E A i ≤ B.R (B.f i) - 3/4 + B.W A i := by
  have h := B.E.mono fun s => B.P.lower fun k => B.allocation_le A s i k
  simp only [Mean.add] at h
  exact h.trans (add_le_add (B.mean_slack _) le_rfl)

private theorem slack_excess (s : S) (k : I) (j : C) :
    max (B.rad s j - B.slack s k j) 0 = B.t s k j := by
  unfold slack t
  congr 1
  ring

private theorem reverse_step (s : S) (i : I) :
    A s i ≤ B.P (fun k => B.slack s k (B.f i)) +
      B.P (fun k => B.t s k (B.f i) - B.g k (B.z s) * B.t s k (B.f i)) +
      2 * B.P (fun k => B.delta A s i (B.f k)) := by
  have hlow : A s i ≤ B.P (fun k =>
      A s i + (1-B.g k (B.z s)) * max (B.rad s (B.f i) - A s i) 0) := by
    rw [B.P.add, B.P.const, B.P.times, B.P.sub, B.P.const]
    exact le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (B.mean_g _)) (le_max_right _ _))
  have h := hlow.trans (B.P.mono fun k =>
    reverse_point (B.g_nn k (B.z s)) (B.g_two k (B.z s))
      (show 0 ≤ B.delta A s i (B.f k) from le_max_right _ _)
      (B.allocation_le A s i k))
  simp only [B.slack_excess, sub_mul, one_mul, Mean.add, Mean.scale] at h
  exact h

/-- The second part of (11) brings the area estimate back into the bound. -/
theorem reverse2 (i : I) :
    piAvg B.E A i ≤ X B.P B.f B.R B.o B.m (B.f i) + 2 * B.W A i := by
  have h := B.E.mono fun s => B.reverse_step A s i
  rw [B.E.add, B.E.add, B.E.scale, B.E.swap B.P
    (fun s k => B.t s k (B.f i) - B.g k (B.z s) * B.t s k (B.f i))] at h
  refine h.trans (add_le_add (add_le_add (B.mean_slack _) (B.P.mono ?_)) le_rfl)
  intro k
  rw [B.E.sub]
  exact sub_le_sub_left (row_area B.E (B.rank k) (fun s => B.t s k) B.z (B.f k)
    (fun s => B.t_nn s k) (fun s => B.t_ord s k)
    (fun s => B.t_z s k) (fun s => B.t_f s k)
    B.hr (B.minR (B.f k)) (B.f i)) _

end OrdinalVote.Bad
end

/-!
# The final scalar estimates for the seven-fourths bound

All estimates are over the reals. The letter `r` denotes the least mean radius,
`v` the excess of a column's mean radius over `r`. We write the two slack
variables directly as `1 - r` and `r - 3/4`.
-/

namespace OrdinalVote

/-- Estimate (14). Multiplication by the reciprocal of the reference score
adds a term whose deficit from the desired bound factors through `1 - r`. -/
theorem theta_estimate {r v : ℝ} (hr : 3/4 ≤ r) (hr1 : r ≤ 1) :
    ((1-(r-3/4))/3 + (r+v-3/4)/(2*(2*r-3/4))) / (r/(2*r-3/4)) ≤
      7/16 + v/(2*r) := by
  have hrp : 0 < r := by linarith
  have hT : 0 < 2*r-3/4 := by linarith
  have ha : 0 ≤ 1-r := by linarith
  have hid : 7/16 + v/(2*r) -
      ((1-(r-3/4))/3 + (r+v-3/4)/(2*(2*r-3/4))) / (r/(2*r-3/4)) =
      (1-r)*(7+32*(1-r))/(48*r) := by
    generalize ht : 2*r-3/4 = t
    have htpos : 0 < t := by linarith
    field_simp
    rw [← ht]
    ring
  apply sub_nonneg.mp
  rw [hid]
  positivity

/-- Shared upper bound for the average deviation from the bend. -/
theorem shared_estimate {r v Z bar W Y : ℝ} (hr : 3/4 ≤ r)
    (hZ : Z = r/(2*r-3/4) * (r-3/4-bar) + (1-r))
    (hW : W ≤ (r-3/4)/r * (1-r))
    (hY : Y ≤ r-3/4-bar+(1-r)+W+v+(r-3/4)/r*v) :
    Y ≤ (Z+v)/(r/(2*r-3/4)) := by
  have hrp : 0 < r := by linarith
  have hT : 0 < 2*r-3/4 := by linarith
  calc
    Y ≤ r-3/4-bar+(1-r)+(r-3/4)/r*(1-r)+v+(r-3/4)/r*v := by
      linarith only [hW, hY]
    _ = (Z+v)/(r/(2*r-3/4)) := by
      rw [hZ]
      generalize ht : 2*r-3/4 = t
      have htpos : 0 < t := by linarith
      field_simp
      rw [← ht]
      ring

/-- Estimate (15). Here `M` is the column average of the excess distances
and `Y` is the average of their positive deviations from the chord bend. -/
theorem column_estimate {r v Z X M Y : ℝ}
    (hr : 3/4 ≤ r) (hr1 : r ≤ 1) (hv : 0 ≤ v) (hZ : 0 ≤ Z)
    (hM : 3/4 ≤ M) (hY : Y ≤ (Z+v)/(r/(2*r-3/4)))
    (hX : X < r+v-3/4 - (1-(r-3/4))/3 * M +
      ((1-(r-3/4))/3 + (r+v-3/4)/(2*(2*r-3/4))) * Y) :
    X + (1-r) < (r-3/4)/4 + v + (7/16 + v/(2*r))*(Z+v) := by
  let β := (1-(r-3/4))/3
  let θ := β + (r+v-3/4)/(2*(2*r-3/4))
  let φ := r/(2*r-3/4)
  have hβ : 0 ≤ β := by dsimp [β]; linarith
  have hθ : 0 ≤ θ := by
    have ht : 0 < 2*r-3/4 := by linarith
    have ht' : 0 ≤ r+v-3/4 := by linarith
    exact add_nonneg hβ (div_nonneg ht' (by positivity))
  have hscale : θ * Y ≤ (7/16 + v/(2*r))*(Z+v) := by
    calc
      θ * Y ≤ θ * ((Z+v)/φ) := mul_le_mul_of_nonneg_left hY hθ
      _ = θ/φ * (Z+v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (theta_estimate hr hr1) (add_nonneg hZ hv)
  have hprod := mul_le_mul_of_nonneg_left hM hβ
  dsimp [θ, β] at hscale hprod
  linarith only [hX, hscale, hprod]

/-- At the reference column, `v = 0` and `Z ≤ X + (1 - r)`. -/
theorem reference_estimate {r Z X : ℝ} (hZ : Z ≤ X + (1-r))
    (hX : X + (1-r) < (r-3/4)/4 + 0 + (7/16 + 0/(2*r))*(Z+0)) :
    Z < 4/9*(r-3/4) := by
  simp only [zero_div, add_zero] at hX
  linarith

/-- The small and large excess cases of the reverse estimate. -/
theorem reverse_estimate {r v Z X p W : ℝ}
    (hr : 3/4 ≤ r) (hv : 0 ≤ v) (hW : 0 ≤ W)
    (hZ : Z < 4/9*(r-3/4))
    (hX : v ≤ 1/3 → X + (1-r) < (r-3/4)/4 + v + (7/16 + v/(2*r))*(Z+v))
    (hp₁ : p ≤ (r-3/4) + v + W) (hp₂ : p ≤ X + 2*W) :
    p + (1-r) ≤ 4/9*(r-3/4) + 7/4*v + 2*W := by
  by_cases hsmall : v ≤ 1/3
  · have hrp : 0 < r := by linarith
    have hzv : Z+v ≤ 4*r/9 := by linarith
    have hterm : v/(2*r)*(Z+v) ≤ 2/9*v := by
      calc
        v/(2*r)*(Z+v) ≤ v/(2*r)*(4*r/9) := mul_le_mul_of_nonneg_left hzv (by positivity)
        _ = 2/9*v := by field_simp; ring
    linarith only [hv, hZ, hX hsmall, hterm, hp₂]
  · linarith only [hsmall, hr, hp₁, hW]

/-- The reverse estimate averaged over supported rows contradicts the strict
upper bound from the reference column. -/
theorem closing {r Z bar W : ℝ} (hr : 3/4 ≤ r) (hr1 : r ≤ 1)
    (hbar : bar ≤ r-3/4)
    (hZ : Z = r/(2*r-3/4) * (r-3/4-bar) + (1-r))
    (hW : W ≤ (r-3/4)/r * (1-r))
    (href : Z < 4/9*(r-3/4))
    (havg : bar + (1-r) ≤ 4/9*(r-3/4) + 7/4*(1-r) + 2*W) : False := by
  have hrp : 0 < r := by linarith
  have hT : 0 < 2*r-3/4 := by linarith
  have hρ : (r-3/4)/r ≤ 1/4 := (div_le_iff₀ hrp).2 (by linarith)
  have hφ : 4/5 ≤ r/(2*r-3/4) := (le_div_iff₀ hT).2 (by linarith)
  have h₁ := mul_le_mul_of_nonneg_right hρ (sub_nonneg.mpr hr1)
  have h₂ := mul_le_mul_of_nonneg_right hφ (sub_nonneg.mpr hbar)
  linarith only [h₁, h₂, hZ, hW, href, havg]

end OrdinalVote

/-!
# Comparing the least mean radius to the mean over voters

The first two lemmas average pointwise inequalities for one fixed column.
The final argument evaluates this estimate at the reference column and
then averages the reverse estimates over rows, using their given weights.
-/

namespace OrdinalVote

/-- The forward error controls the mean displacement past the bend. -/
private theorem bend_average {I : Type} [Fintype I] (P : Mean I)
    (p g pi W : I → ℝ) {r s Z : ℝ}
    (hr : 3/4 ≤ r) (hs : r ≤ s) (hp : P p = 1)
    (hZ : Z = r/(2*r-3/4)*(r-3/4-P pi) + (1-r))
    (hp₁ : ∀ i, pi i ≤ p i - 3/4 + W i)
    (hW0 : ∀ i, 0 ≤ W i) (hW : P W ≤ (r-3/4)/r*(1-r))
    (hD : P (fun i => max (pi i - (s - g i)) 0) ≤ (r-3/4)/r*(s-r)) :
    P (fun i => max (g i - 3/4 + (p i-r)) 0) ≤ (Z+(s-r))/(r/(2*r-3/4)) := by
  apply shared_estimate hr hZ hW
  have hpt : P (fun i => max (g i - 3/4 + (p i-r)) 0) ≤
      P (fun i => p i - 3/4 - pi i + W i + (s-r) + max (pi i - (s - g i)) 0) := by
    apply P.mono
    intro i
    apply max_le
    · linarith only [hW0 i, le_max_left (pi i - (s - g i)) 0]
    · linarith only [hp₁ i, hs, le_max_right (pi i - (s - g i)) 0]
  simp only [P.add, P.sub, P.const, hp] at hpt
  linarith only [hpt, hD]

/-- A positive column mean supplies a positive-weight row where the
chord inequality is strict. Zero-weight rows are allowed. -/
private theorem chord_average {I : Type} [Fintype I] (P : Mean I)
    (p g : I → ℝ) {r s : ℝ}
    (hr : 3/4 ≤ r) (hr1 : r ≤ 1) (hs : r ≤ s) (hs2 : s ≤ 2*r)
    (hp : ∀ i, r ≤ p i) (hg : ∀ i, 0 ≤ g i) (hgs : ∀ i, g i ≤ s)
    (hM : 3/4 ≤ P g) :
    s - 3/4 + P (fun i => g i - area r (p i) (g i)) <
    s - 3/4 - (1-(r-3/4))/3 * P g +
      ((1-(r-3/4))/3 + (s-3/4)/(2*(2*r-3/4))) *
        P (fun i => max (g i - 3/4 + (p i-r)) 0) := by
  let L := fun i => (1 + (1-(r-3/4))/3) * g i -
      ((1-(r-3/4))/3 + (s-3/4)/(2*(2*r-3/4))) * max (g i - 3/4 + (p i-r)) 0
  let A := fun i => area r (p i) (g i)
  have hpt : ∀ i, L i ≤ A i := by
    intro i
    have h := chord hr hr1 (sub_nonneg.mpr (hp i)) (hg i) (hgs i) hs hs2
    rw [show r + (p i - r) = p i by ring] at h
    exact h
  obtain ⟨k, hw, hk⟩ := P.pos_atom (by linarith only [hM] : 0 < P g)
  have hlt := chord_strict hr hr1 (sub_nonneg.mpr (hp k)) hk (hgs k) hs hs2
  rw [show r + (p k - r) = p k by ring] at hlt
  have h := P.strict hpt hw hlt
  dsimp [L, A] at h
  rw [P.sub, P.scale, P.scale] at h
  rw [P.sub]
  linarith only [h]

/-- Once the reference and transfer inequalities hold, a bad scenario
mixture is impossible. Only the final average uses columns of the form f i. -/
theorem finish {I C : Type} [Fintype I] (P : Mean I) (f : I → C) (o : C)
    (R : C → ℝ) (m : I → C → ℝ) (pi W : I → ℝ)
    (hr : 3/4 ≤ R o) (hmin : ∀ j, R o ≤ R j)
    (hnorm : P (fun i => R (f i)) = 1)
    (hm : ∀ i j, 0 ≤ m i j) (hmR : ∀ i j, m i j ≤ R j)
    (hM : ∀ j, 3/4 ≤ P (fun i => m i j))
    (hbar : P pi ≤ R o - 3/4)
    (hW : ∀ i, 0 ≤ W i)
    (hWavg : P W ≤ (R o - 3/4) / R o * (1 - R o))
    (hstar : R o / (2 * R o - 3/4) * (R o - 3/4 - P pi) ≤
      X P f R o m o)
    (hp1 : ∀ i, pi i ≤ R (f i) - 3/4 + W i)
    (hp2 : ∀ i, pi i ≤ X P f R o m (f i) + 2 * W i)
    (hD : ∀ j, P (fun i => max (pi i - (R j - m i j)) 0) ≤
      (R o - 3/4) / R o * (R j - R o)) : False := by
  have hr1 : R o ≤ 1 :=
    (P.lower (f := fun i => R (f i)) (fun i => hmin (f i))).trans_eq hnorm
  let Z := R o / (2 * R o - 3/4) * (R o - 3/4 - P pi) + (1 - R o)
  have hZ : Z = R o / (2 * R o - 3/4) * (R o - 3/4 - P pi) + (1 - R o) := rfl
  have hZ0 : 0 ≤ Z :=
    add_nonneg (mul_nonneg (div_nonneg (by linarith only [hr]) (by linarith only [hr]))
      (sub_nonneg.mpr hbar)) (sub_nonneg.mpr hr1)

  -- First apply the chord to every column close to the reference radius.
  have hcol : ∀ j, R j - R o ≤ 1/3 →
      X P f R o m j + (1-R o) <
        (R o-3/4)/4 + (R j-R o) + (7/16 + (R j-R o)/(2*R o))*(Z+(R j-R o)) := by
    intro j hj
    have hY := bend_average P (fun i => R (f i)) (fun i => m i j) pi W
      hr (hmin j) hnorm hZ hp1 hW hWavg (hD j)
    apply column_estimate hr hr1 (sub_nonneg.mpr (hmin j)) hZ0 (hM j) hY
    rw [show R o + (R j - R o) = R j by ring]
    exact chord_average P (fun i => R (f i)) (fun i => m i j)
      hr hr1 (hmin j) (by linarith only [hr, hj])
      (fun i => hmin (f i)) (fun i => hm i j) (fun i => hmR i j) (hM j)

  -- The reference column need not be in the image of f.
  have href : Z < 4/9 * (R o-3/4) := by
    have h := hcol o (by norm_num)
    rw [sub_self] at h
    have hZX : Z ≤ X P f R o m o + (1-R o) := add_le_add hstar (le_refl _)
    exact reference_estimate hZX h

  -- Use the reverse estimate on the supported columns and average.
  apply closing hr hr1 hbar hZ hWavg href
  have hpt : ∀ i, pi i + (1-R o) ≤
      4/9*(R o-3/4) + 7/4*(R (f i)-R o) + 2*W i := by
    intro i
    exact reverse_estimate hr (sub_nonneg.mpr (hmin (f i))) (hW i) href (hcol (f i))
      (by linarith only [hp1 i]) (hp2 i)
  have havg := P.mono hpt
  simp only [P.add, P.sub, P.scale, P.const, hnorm] at havg
  exact havg

end OrdinalVote

/-! The comparison minimizing the split area also controls the slack lost
when moving to any other column. This is the forward estimate (9). -/
noncomputable section
namespace OrdinalVote
namespace Bad
variable {I C S : Type} [Fintype I] [Fintype C] [Fintype S]
variable (B : Bad I C S)

theorem cancellation (s : S) (j : C) :
    B.Q (B.z s) * max (B.len s - B.rad s j) 0 ≤ B.ell s j * B.Q j := by
  rcases le_total (B.len s - B.rad s j) 0 with h|h
  · rw [max_eq_right h, mul_zero]
    exact mul_nonneg (B.ell_nn s j) (B.Q_nn j)
  rw [max_eq_left h, mul_sub, B.len_eq]
  have hle : B.rad s B.o - B.ell s j ≤ B.rad s j := by
    unfold ell
    linarith only [le_max_left (B.rad s B.o - B.rad s j) 0]
  have hx := B.pick_le s j
  change B.penalty s (B.pick s) ≤ (B.rad s B.o - B.ell s j) * B.Q (B.z s) +
    B.ell s j * B.Q j at hx
  linarith only [hx, mul_le_mul_of_nonneg_right hle (B.Q_nn (B.z s))]

theorem forward_scenario (s : S) (j : C) :
    B.P (fun i => B.delta B.mass s i j) ≤
      (B.R j - B.r) / B.r * B.P (fun i => B.D s i B.o) := by
  have hpt (i : I) : B.delta B.mass s i j ≤
      B.q i (B.z s) * max (B.len s - B.rad s j) 0 +
      B.q i j * (B.D s i B.o - B.ell s j) :=
    forward_point (B.q_nn _ _) (B.q_one _ _) (B.q_nn _ _) (B.len_le s)
      (B.len_nn s) (B.rad_nn s j) (B.t_nn s i j) (B.t_le s i B.o)
      (B.z_before s i) (fun hj => (B.t_ord s i _ _ (B.q_after i j hj)).trans
        (B.t_le s i j)) (B.q_follow s i j) (B.t_le s i j)
  have hsum := B.P.mono hpt
  simp only [mul_sub, Mean.add, Mean.sub, Mean.times] at hsum
  have hub : B.P (fun i => B.q i j * B.D s i B.o) ≤
      (B.R j - B.r) / B.r * B.P (fun i => B.D s i B.o) := by
    rw [← B.P.scale]
    exact B.P.mono fun i => mul_le_mul_of_nonneg_right (B.q_bound i j) (B.D_nn s i _)
  have hc := B.cancellation s j
  unfold Q at hc
  linarith only [hc, hsum, hub]

theorem forward (j : C) :
    B.E (fun s => B.P (fun i => B.delta B.mass s i j)) ≤
        (B.r - 3/4) / B.r * (B.R j - B.r) := by
  refine (B.E.mono fun s => B.forward_scenario s j).trans ?_
  rw [B.E.scale]
  refine (mul_le_mul_of_nonneg_left B.D_mean
    (div_nonneg (sub_nonneg.mpr (B.minR j)) B.rp.le)).trans ?_
  exact le_of_eq (by ring)

include B in
theorem impossible : False := by
  exact finish B.P B.f B.o B.R B.m (piAvg B.E B.mass) (B.W B.mass)
    B.hr B.minR B.mean_R B.m_nn B.m_le B.mean_m B.bar_le
    (B.W_nn B.mass) (B.W_bound B.mass B.forward)
    (B.reference B.pick B.mass B.mass_eq)
    (B.reverse1 B.mass) (B.reverse2 B.mass) (B.averaged_forward B.mass B.forward)

end Bad

/-- No finite distribution of compatible scenarios can make all candidates
cost at least 7/4, when the mean benchmark cost is one. -/
theorem no_bad : NoBad := by
  intro I C S instI instC instS P E f rank d z hn hs hd ht ho hnorm hbad
  letI : Nonempty C := ⟨f (Classical.choice P.nonempty)⟩
  obtain ⟨o, hbest⟩ := argmin (fun j => E (fun s => d s j (z s)))
  let B : Bad I C S := ⟨P, E, f, rank, d, z, hn, hs, hd, ht, ho, hnorm, hbad, o, hbest⟩
  exact B.impossible

end OrdinalVote
end

/-!
# Finite actions and an arbitrary family of scenarios

A loss is measured relative to the desired bound, so success means nonpositive
expected loss. The proof needs no topology on the scenario set. For finitely many
scenarios minimize the sum of squared positive violations over the action simplex.
A nonzero residual would give a distribution on scenarios and hence a pure action
whose loss has nonpositive inner product with that residual. Mixing toward this
action strictly decreases the objective. Compactness then handles all scenarios.
-/

namespace OrdinalVote

open Finset

private theorem mix_square {a b : ℝ} (ha : 0 ≤ a) (x z : ℝ) :
    max (a * x + b * z) 0 ^ 2 ≤
      a ^ 2 * max x 0 ^ 2 + (2 * a * b) * (max x 0 * z) + b ^ 2 * z ^ 2 := by
  have h : a * x + b * z ≤ a * max x 0 + b * z :=
    add_le_add (mul_le_mul_of_nonneg_left (le_max_left x 0) ha) le_rfl
  calc
    _ ≤ (a * max x 0 + b * z) ^ 2 := by
      rcases le_total 0 (a * x + b * z) with h0 | h0
      · rw [max_eq_left h0]
        exact pow_le_pow_left₀ h0 h 2
      · rw [max_eq_right h0, zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
    _ = _ := by ring

private theorem mixing_improves {A B M : ℝ}
    (ha : 0 < A) (hb : 0 ≤ B) (hm : M ≤ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ 0 ≤ 1 - t ∧
      (1 - t) ^ 2 * A + (2 * (1 - t) * t) * M + t ^ 2 * B < A := by
  let t := A / (A + B)
  have hden := add_pos_of_pos_of_nonneg ha hb
  have ht : 0 < t := div_pos ha hden
  have h₁ : 0 ≤ 1 - t :=
    sub_nonneg.mpr ((div_le_one hden).mpr (le_add_of_nonneg_right hb))
  have he : t * (A + B) = A := div_mul_cancel₀ _ hden.ne'
  refine ⟨t, ht.le, h₁, ?_⟩
  have hcross := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg (zero_le_two : (0 : ℝ) ≤ 2) h₁) ht.le) hm
  calc
    _ ≤ (1 - t) ^ 2 * A + t ^ 2 * B :=
      add_le_add (add_le_of_nonpos_right hcross) le_rfl
    _ = A - t * A + t * (t * (A + B) - A) := by ring
    _ = A - t * A := by rw [he, sub_self, mul_zero, add_zero]
    _ < A := sub_lt_self _ (mul_pos ht ha)

private theorem finite_minimax {C S : Type} [Fintype C] [Nonempty C] [Fintype S]
    (loss : S → C → ℝ)
    (h : ∀ w : S → ℝ, (∀ s, 0 ≤ w s) → (∑ s, w s) = 1 →
      ∃ j, (∑ s, w s * loss s j) ≤ 0) :
    ∃ p ∈ stdSimplex ℝ C, ∀ s, (∑ j, p j * loss s j) ≤ 0 := by
  classical
  let L (p : C → ℝ) (s : S) := ∑ j, p j * loss s j
  let F (p : C → ℝ) := ∑ s, max (L p s) 0 ^ 2
  have hF : Continuous F := by
    refine continuous_finset_sum _ fun s _ => Continuous.pow ?_ 2
    refine Continuous.max ?_ continuous_const
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  have hne : (stdSimplex ℝ C).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary C)⟩
  obtain ⟨p, hp, hmin⟩ := (isCompact_stdSimplex C).exists_isMinOn hne hF.continuousOn
  refine ⟨p, hp, ?_⟩
  intro s₀
  change L p s₀ ≤ 0
  by_contra! hviol
  let y (s : S) := max (L p s) 0
  have hy (s : S) : 0 ≤ y s := le_max_right _ _
  have hy₀ : 0 < y s₀ := hviol.trans_le (le_max_left _ _)
  let Z := ∑ s, y s
  have hZ : 0 < Z :=
    hy₀.trans_le (Finset.single_le_sum (fun s _ => hy s) (Finset.mem_univ s₀))
  have hA : 0 < F p :=
    (pow_pos hy₀ 2).trans_le
      (Finset.single_le_sum (f := fun s => y s ^ 2)
        (fun s _ => sq_nonneg _) (Finset.mem_univ s₀))
  obtain ⟨j, hj⟩ := h (fun s => Z⁻¹ * y s)
    (fun s => mul_nonneg (inv_pos.mpr hZ).le (hy s))
    (by rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hZ.ne')
  simp only [mul_assoc, ← Finset.mul_sum] at hj
  have hM : (∑ s, y s * loss s j) ≤ 0 :=
    nonpos_of_mul_nonpos_right hj (inv_pos.mpr hZ)
  have hB : 0 ≤ ∑ s, loss s j ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  obtain ⟨t, ht, ht₁, hbetter⟩ := mixing_improves hA hB hM
  let q := (1 - t) • p + t • (fun i : C => if j = i then (1 : ℝ) else 0)
  have hq : q ∈ stdSimplex ℝ C :=
    convex_stdSimplex ℝ C hp (ite_eq_mem_stdSimplex ℝ j) ht₁ ht (sub_add_cancel _ _)
  have hL (s : S) : L q s = (1 - t) * L p s + t * loss s j := by
    simp only [L, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [ite_mul]
  have hu : F q ≤ (1 - t) ^ 2 * F p +
      (2 * (1 - t) * t) * (∑ s, y s * loss s j) + t ^ 2 * (∑ s, loss s j ^ 2) := by
    unfold F
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [hL]
    exact mix_square ht₁ (L p s) (loss s j)
  exact (not_lt_of_ge (isMinOn_iff.mp hmin q hq)) (hu.trans_lt hbetter)

/-- A finite collection of actions has a single lottery of nonpositive loss on
all scenarios if every finite distribution of scenarios admits a good action. -/
theorem minimax {C D : Type} [Fintype C] [Nonempty C] (loss : D → C → ℝ)
    (h : ∀ (S : Type) [Fintype S] (d : S → D) (w : S → ℝ),
      (∀ s, 0 ≤ w s) → (∑ s, w s) = 1 → ∃ j, (∑ s, w s * loss (d s) j) ≤ 0) :
    ∃ p : C → ℝ, (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      ∀ d, (∑ j, p j * loss d j) ≤ 0 := by
  classical
  let T (d : D) := {p : C → ℝ | (∑ j, p j * loss d j) ≤ 0}
  have hc (d : D) : IsClosed (T d) := by
    apply isClosed_le _ continuous_const
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  have hf (u : Finset D) : (stdSimplex ℝ C ∩ ⋂ d ∈ u, T d).Nonempty := by
    obtain ⟨p, hp, hu⟩ := finite_minimax (fun d : ↥u => loss d.val) (h ↥u Subtype.val)
    exact ⟨p, hp, Set.mem_iInter₂.mpr (fun d hd => hu ⟨d, hd⟩)⟩
  obtain ⟨p, hp, ht⟩ := (isCompact_stdSimplex C).inter_iInter_nonempty T hc hf
  have hall : ∀ d, p ∈ T d := Set.mem_iInter.mp ht
  exact ⟨p, hp.1, hp.2, hall⟩

end OrdinalVote

/-!
# Metric minimum cuts

Select a vertex with least crossing weight on one side. If the other side has
at least two vertices, each other vertex on the first side can pay for its edge
to the selected vertex using its own crossing weight.
-/

namespace OrdinalVote

open Finset

/-- Every nontrivial cut in a finite pseudometric has a singleton cut of at
most the same weight. The diagonal vanishes, so the singleton cost is a sum
over the entire vertex set. -/
theorem singleton_le_cut {C : Type} [Fintype C] [DecidableEq C] (d : C → C → ℝ)
    (hn : ∀ i j, 0 ≤ d i j) (hs : ∀ i j, d i j = d j i) (hd : ∀ i, d i i = 0)
    (ht : ∀ i j k, d i j ≤ d i k + d k j)
    (U : Finset C) (hU : U.Nonempty) (hV : Uᶜ.Nonempty) :
    ∃ j, (∑ i, d i j) ≤ ∑ i ∈ U, ∑ k ∈ Uᶜ, d i k := by
  by_cases h₁ : Uᶜ.card = 1
  · obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h₁
    refine ⟨j, ?_⟩
    rw [← U.sum_add_sum_compl (fun i => d i j), hj]
    simp [hd]
  have hc : 2 ≤ Uᶜ.card := Nat.lt_of_le_of_ne (Finset.card_pos.mpr hV) (Ne.symm h₁)
  have hc' : (2 : ℝ) ≤ Uᶜ.card := by exact_mod_cast hc
  let w (i : C) := ∑ k ∈ Uᶜ, d i k
  obtain ⟨j, hj, hmin⟩ := U.exists_min_image w hU
  have hbound (i : C) (hi : i ∈ U) : d i j + (if j = i then w j else 0) ≤ w i := by
    by_cases he : j = i
    · subst i
      simp [hd]
    rw [if_neg he, add_zero]
    have htri : 2 * d i j ≤ w i + w j := by
      calc
        _ ≤ (Uᶜ.card : ℝ) * d i j := mul_le_mul_of_nonneg_right hc' (hn i j)
        _ = ∑ _k ∈ Uᶜ, d i j := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Uᶜ, (d i k + d j k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [hs j k]
          exact ht i j k
        _ = w i + w j := Finset.sum_add_distrib
    linarith only [htri, hmin i hi]
  have hsum := Finset.sum_le_sum hbound
  have hjw : (∑ i ∈ U, if j = i then w j else 0) = w j := by
    rw [Finset.sum_eq_single_of_mem j hj]
    · simp
    · exact fun i _ hne => if_neg (Ne.symm hne)
  rw [Finset.sum_add_distrib, hjw] at hsum
  refine ⟨j, ?_⟩
  rw [← U.sum_add_sum_compl (fun i => d i j)]
  have hsym : (∑ i ∈ Uᶜ, d i j) = w j :=
    Finset.sum_congr rfl (fun i _ => hs i j)
  rw [hsym]
  exact hsum

end OrdinalVote

/-!
# From normalized mixtures to ordinal voting

The theorem `no_bad` is used only in the positive-mean case. We scale an
entire finite collection by a common constant, so zero-cost benchmarks need
no separate restrictions on eligible candidates. The compact set in the
minimax argument is the simplex of lotteries.
-/

noncomputable section
namespace OrdinalVote

/-- Pseudometric conditions, allowing distinct points at distance zero. -/
structure IsDistance {X : Type} (d : X → X → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ d i j
  symm : ∀ i j, d i j = d j i
  diag : ∀ i, d i i = 0
  tri : ∀ i j k, d i j ≤ d i k + d k j

private theorem response {I C S : Type} [Fintype I] [Fintype C] [Fintype S]
    (P : Mean I) (E : Mean S) (f : I → C) (rank : I → C → ℕ)
    (d : S → C → C → ℝ) (z : S → C)
    (hd : ∀ s, IsDistance (d s))
    (hr : ∀ s i j k, rank i j ≤ rank i k → d s (f i) j ≤ d s (f i) k) :
    ∃ j, E (fun s => P (fun i => d s (f i) j)) ≤
      7/4 * E (fun s => P (fun i => d s (f i) (z s))) := by
  let μ := E (fun s => P (fun i => d s (f i) (z s)))
  by_cases hμ : 0 < μ
  · by_contra! bad
    refine no_bad P E f rank (fun s j k => d s j k / μ) z
      (fun s j k => div_nonneg ((hd s).nn j k) hμ.le)
      (fun s j k => congrArg (· / μ) ((hd s).symm j k))
      (fun s j => by simp only [(hd s).diag j, zero_div]) ?_ ?_ ?_ ?_
    · intro s i j k
      rw [← add_div]
      exact div_le_div_of_nonneg_right ((hd s).tri i j k) hμ.le
    · exact fun s i j k h => div_le_div_of_nonneg_right (hr s i j k h) hμ.le
    · simp only [Mean.div]
      exact div_self hμ.ne'
    · intro j
      simp only [Mean.div]
      exact (le_div_iff₀ hμ).mpr (bad j).le
  · -- A row with minimum expected distance to the benchmark suffices.
    letI : Nonempty I := P.nonempty
    obtain ⟨i, hi⟩ := argmin (fun i => E (fun s => d s (f i) (z s)))
    have hb : E (fun s => d s (f i) (z s)) ≤ μ :=
      (P.lower hi).trans_eq (P.swap E (fun i s => d s (f i) (z s)))
    refine ⟨f i, ?_⟩
    calc
      _ ≤ E (fun s => P (fun k => d s (f k) (z s) + d s (f i) (z s))) := by
        refine E.mono fun s => P.mono fun k => ?_
        rw [(hd s).symm (f i) (z s)]
        exact (hd s).tri (f k) (f i) (z s)
      _ = μ + E (fun s => d s (f i) (z s)) := by
        simp only [P.add, P.const, E.add, μ]
      _ ≤ 7/4 * μ := by linarith only [hb, hμ]

private structure Scenario {I C : Type} (f : I → C) (rank : I → C → ℕ) where
  dist : C → C → ℝ
  metric : IsDistance dist
  ordered : ∀ i j k, rank i j ≤ rank i k → dist (f i) j ≤ dist (f i) k
  benchmark : C

/-- Voters have known weights and occupy candidate sites. Sites with no voters
remain available both as outputs and as benchmarks. -/
theorem weighted_lottery {I C : Type} [Fintype I] [Fintype C] [Nonempty C]
    (P : Mean I) (f : I → C) (rank : I → C → ℕ) :
    ∃ p : Mean C, ∀ d : C → C → ℝ, IsDistance d →
      (∀ i j k, rank i j ≤ rank i k → d (f i) j ≤ d (f i) k) →
      ∀ z, p (fun j => P (fun i => d (f i) j)) ≤ 7/4 * P (fun i => d (f i) z) := by
  let loss (x : Scenario f rank) (j : C) :=
    P (fun i => x.dist (f i) j) - 7/4 * P (fun i => x.dist (f i) x.benchmark)
  have good : ∀ (S : Type) [Fintype S] (x : S → Scenario f rank) (w : S → ℝ),
      (∀ s, 0 ≤ w s) → (∑ s, w s) = 1 → ∃ j, (∑ s, w s * loss (x s) j) ≤ 0 := by
    intro S _ x w hw h₁
    let E : Mean S := ⟨w, hw, h₁⟩
    obtain ⟨j, hj⟩ := response P E f rank (fun s => (x s).dist)
      (fun s => (x s).benchmark) (fun s => (x s).metric) (fun s => (x s).ordered)
    refine ⟨j, ?_⟩
    change E (fun s => loss (x s) j) ≤ 0
    unfold loss
    rw [E.sub, E.scale]
    exact sub_nonpos.mpr hj
  obtain ⟨p, hp, h₁, h⟩ := minimax loss good
  let Q : Mean C := ⟨p, hp, h₁⟩
  refine ⟨Q, ?_⟩
  intro d hd hr z
  have hq := h ⟨d, hd, hr, z⟩
  change Q (fun j => P (fun i => d (f i) j) - 7/4 * P (fun i => d (f i) z)) ≤ 0 at hq
  rw [Q.sub, Q.const] at hq
  exact sub_nonpos.mp hq

private def uniform (I : Type) [Fintype I] [Nonempty I] : Mean I where
  w _ := (Fintype.card I : ℝ)⁻¹
  nn _ := by positivity
  total := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)

private theorem uniform_avg {I : Type} [Fintype I] [Nonempty I] (g : I → ℝ) :
    uniform I g = (∑ i, g i) / Fintype.card I := by
  simp only [Mean.avg, uniform, ← Finset.mul_sum, div_eq_inv_mul]

private theorem uniform_lottery
    {I C : Type} [Fintype I] [Nonempty I] [Fintype C] [Nonempty C]
    (f : I → C) (rank : I → C → ℕ) :
    ∃ p : Mean C, ∀ d : C → C → ℝ, IsDistance d →
      (∀ i j k, rank i j ≤ rank i k → d (f i) j ≤ d (f i) k) →
      ∀ z, p (fun j => ∑ i, d (f i) j) ≤ 7/4 * ∑ i, d (f i) z := by
  obtain ⟨p, hp⟩ := weighted_lottery (uniform I) f rank
  refine ⟨p, ?_⟩
  intro d hd hr z
  have h := hp d hd hr z
  simp only [uniform_avg, p.div, ← mul_div_assoc] at h
  exact (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < Fintype.card I)).mp h

/-- A single lottery depends only on the reported ranks. It competes with every
candidate for every compatible pseudometric on the disjoint union of voters and
candidates. Zero decisiveness says each voter is at distance zero from some
candidate, which implies distance zero to its first choice. -/
theorem zero_decisive
    {I C : Type} [Fintype I] [Nonempty I] [Fintype C] [Nonempty C] (rank : I → C → ℕ) :
    ∃ p : Mean C, ∀ d : (I ⊕ C) → (I ⊕ C) → ℝ, IsDistance d →
      (∀ i j k, rank i j ≤ rank i k → d (.inl i) (.inr j) ≤ d (.inl i) (.inr k)) →
      (∀ i, ∃ j, d (.inl i) (.inr j) = 0) →
      ∀ z, p (fun j => ∑ i, d (.inl i) (.inr j)) ≤ 7/4 * ∑ i, d (.inl i) (.inr z) := by
  have first (i : I) : ∃ j, ∀ k, rank i j ≤ rank i k := by
    obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image (rank i) Finset.univ_nonempty
    exact ⟨j, fun k => hj k (Finset.mem_univ _)⟩
  let f (i : I) := (first i).choose
  obtain ⟨p, hp⟩ := uniform_lottery f rank
  refine ⟨p, ?_⟩
  intro d hd hr h₀ z
  have hz (i : I) : d (.inl i) (.inr (f i)) = 0 := by
    obtain ⟨j, hj⟩ := h₀ i
    exact le_antisymm ((hr i (f i) j ((first i).choose_spec j)).trans_eq hj) (hd.nn _ _)
  let dc (j k : C) := d (.inr j) (.inr k)
  have he (i : I) (j : C) : dc (f i) j = d (.inl i) (.inr j) := by
    have h₁ := hd.tri (.inr (f i)) (.inr j) (.inl i)
    rw [hd.symm (.inr (f i)) (.inl i), hz, zero_add] at h₁
    have h₂ := hd.tri (.inl i) (.inr j) (.inr (f i))
    rw [hz, zero_add] at h₂
    exact le_antisymm h₁ h₂
  have hdc : IsDistance dc :=
    ⟨fun j k => hd.nn (.inr j) (.inr k), fun j k => hd.symm (.inr j) (.inr k),
     fun j => hd.diag (.inr j), fun i j k => hd.tri (.inr i) (.inr j) (.inr k)⟩
  have hrc : ∀ i j k, rank i j ≤ rank i k → dc (f i) j ≤ dc (f i) k := by
    intro i j k hik
    rw [he, he]
    exact hr i j k hik
  simpa only [he] using hp dc hdc hrc z

/-- One voter per candidate site, with uniformly weighted costs. -/
theorem peer_selection {C : Type} [Fintype C] [Nonempty C]
    (rank : C → C → ℕ) :
    ∃ p : Mean C, ∀ d : C → C → ℝ, IsDistance d →
      (∀ i j k, rank i j ≤ rank i k → d i j ≤ d i k) →
      ∀ z, p (fun j => ∑ i, d i j) ≤ 7/4 * ∑ i, d i z :=
  uniform_lottery id rank

/-- Draw a vertex and isolate it. Its expected crossing weight is at most
seven quarters of the weight of every nontrivial cut. -/
theorem metric_min_cut {C : Type} [Fintype C] [DecidableEq C] [Nontrivial C]
    (rank : C → C → ℕ) :
    ∃ p : Mean C, ∀ d : C → C → ℝ, IsDistance d →
      (∀ i j k, rank i j ≤ rank i k → d i j ≤ d i k) →
      ∀ U : Finset C, U.Nonempty → Uᶜ.Nonempty →
        p (fun j => ∑ i ∈ ({j} : Finset C), ∑ k ∈ ({j} : Finset C)ᶜ, d i k) ≤
          7/4 * ∑ i ∈ U, ∑ k ∈ Uᶜ, d i k := by
  obtain ⟨p, hp⟩ := peer_selection rank
  refine ⟨p, ?_⟩
  intro d hd hr U hU hV
  obtain ⟨z, hz⟩ := singleton_le_cut d hd.nn hd.symm hd.diag hd.tri U hU hV
  have he (j : C) : (∑ i ∈ ({j} : Finset C), ∑ k ∈ ({j} : Finset C)ᶜ, d i k) =
      ∑ i, d i j := by
    rw [Finset.sum_singleton, ← Finset.sum_add_sum_compl ({j} : Finset C) (fun i => d i j),
      Finset.sum_singleton, hd.diag, zero_add]
    exact Finset.sum_congr rfl (fun i _ => hd.symm j i)
  simp only [he]
  exact (hp d hd hr z).trans (mul_le_mul_of_nonneg_left hz (by norm_num))

end OrdinalVote
end

-- Kernel dependency audit for the complete statements.
#print axioms OrdinalVote.no_bad
#print axioms OrdinalVote.weighted_lottery
#print axioms OrdinalVote.zero_decisive
#print axioms OrdinalVote.peer_selection
#print axioms OrdinalVote.metric_min_cut
