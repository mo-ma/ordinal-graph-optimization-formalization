import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# Ordinal Max-Cut on finite metrics

Lean 4.19.0 and mathlib v4.19.0. All imports are from mathlib.

* `OrdinalMaxCut.maxcut_lower` proves the unconditional 3/2 lower bound
  for randomized algorithms, even with a strict global ordering on the line.
* `OrdinalMaxCut.rule65_sharp` proves an unconditional obstruction for the
  specified four-interval rule at every factor below 65/42.
* `OrdinalMaxCut.Blocks.upper65` proves a conditional guarantee of 42/65 of
  every cut. The key hypothesis here is `Blocks.Certificate65`.
  The file VerifiedMaxCut.lean proves this hypothesis for the entire interval.
* `OrdinalMaxCut.small_side` proves the comparison directly for a comparator
  whose smaller side has mass at most 1/128. It uses no such certificate.

* `OrdinalMaxCut.proper_upper65` and `OrdinalMaxCut.proper_sharp` include
  a singleton fallback to ensure a nonempty, proper output. The former
  uses the same hypothesis in this file, and the latter is unconditional.

Rank zero is farthest. The pivot is included at the end of its own row.
Output values count each unordered crossing pair once. The proof constructs
a stationary law and its output distribution. Running time and the exact
stopping-time implementation are outside its scope.
-/

set_option autoImplicit false

namespace OrdinalMaxCut
open scoped BigOperators Classical
variable {V : Type} [Fintype V]

/-- The cut counts each crossing pair once, oriented from true to false. -/
noncomputable def cut (d : V → V → ℝ) (a : V → Bool) : ℝ :=
  ∑ x, ∑ y, if a x = true ∧ a y = false then d x y else 0

/-- Expected cut value under independent rounding with marginal probabilities q. -/
noncomputable def score (d : V → V → ℝ) (q : V → ℝ) : ℝ :=
  ∑ x, ∑ y, q x * (1 - q y) * d x y

private noncomputable def coin (q : V → ℝ) (x : V) (b : Bool) : ℝ :=
  if b then q x else 1 - q x

/-- Probability of a complete assignment under independent rounding. -/
noncomputable def prob (q : V → ℝ) (a : V → Bool) : ℝ :=
  ∏ x, coin q x (a x)

theorem prob_sum (q : V → ℝ) : (∑ a, prob q a) = 1 := by
  unfold prob
  rw [← Fintype.prod_sum (coin q)]
  simp [coin]

theorem prob_nonneg (q : V → ℝ) (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1)
    (a : V → Bool) : 0 ≤ prob q a := by
  refine Finset.prod_nonneg fun x _ => ?_
  unfold coin
  split
  · exact (hq x).1
  · exact sub_nonneg.mpr (hq x).2

/-- Independence for the two endpoints of a directed crossing pair. -/
private theorem pair_prob (q : V → ℝ) (x y : V) (hne : x ≠ y) :
    (∑ a : V → Bool, if a x = true ∧ a y = false then prob q a else 0) =
        q x * (1 - q y) := by
  let restricted (z : V) (b : Bool) :=
    if (x = z → b = true) ∧ (y = z → b = false) then coin q z b else 0
  calc
    _ = ∑ a : V → Bool, ∏ z, restricted z (a z) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      split
      · next h =>
          refine Finset.prod_congr rfl fun z _ => ?_
          exact (if_pos ⟨fun he => he ▸ h.1, fun he => he ▸ h.2⟩).symm
      · next h =>
          symm
          by_cases hx : a x = true
          · apply Finset.prod_eq_zero (Finset.mem_univ y)
            exact if_neg (fun hh => h ⟨hx, hh.2 rfl⟩)
          · apply Finset.prod_eq_zero (Finset.mem_univ x)
            exact if_neg (fun hh => hx (hh.1 rfl))
    _ = ∏ z, ∑ b, restricted z b := (Fintype.prod_sum restricted).symm
    _ = ∏ z, (if x = z then q z else 1) * (if y = z then 1 - q z else 1) := by
      refine Finset.prod_congr rfl fun z _ => ?_
      by_cases hx : x = z
      · subst z
        simp [restricted, coin, hne.symm]
      by_cases hy : y = z
      · subst z
        simp [restricted, coin, hne]
      simp [restricted, coin, hx, hy]
    _ = _ := by rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq, Fintype.prod_ite_eq]

theorem score_eq (d : V → V → ℝ) (hd : ∀ x, d x x = 0) (q : V → ℝ) :
    (∑ a, prob q a * cut d a) = score d q := by
  unfold cut score
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hne : x = y
  · subst y
    simp [hd]
  rw [← pair_prob q x y hne, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  split <;> simp

end OrdinalMaxCut

noncomputable section
namespace OrdinalMaxCut

abbrev Sites (t : ℕ) := Option (Bool × Fin t)

def left (t : ℕ) : Sites t → ℝ
  | none => 1
  | some (u, _) => if u then 0 else 1/2

def right (t : ℕ) : Sites t → ℝ
  | none => 1
  | some _ => 0

variable {t : ℕ}

def line (x : Sites t → ℝ) (i j : Sites t) : ℝ := |x i - x j|

def StrictEdges (x : Sites t → ℝ) : Prop :=
  Function.Injective x ∧ ∀ i j k l, i ≠ j → k ≠ l → line x i j = line x k l →
    (i = k ∧ j = l) ∨ (i = l ∧ j = k)

def SameOrder (x y : Sites t → ℝ) : Prop :=
  ∀ i j k l, line x i j ≤ line x k l ↔ line y i j ≤ line y k l

end OrdinalMaxCut
end

noncomputable section
namespace OrdinalMaxCut
namespace LineConstruction

variable {t : ℕ}

/-! Dyadic offsets make all unordered pair sums distinct. -/

private theorem dyad_dom {i j : ℕ} (h : i < j) :
    (2 : ℝ)^i * 2 ≤ (2 : ℝ)^j := by
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

private theorem sorted_dyads {i j k l : ℕ} (hi : i ≤ j) (hk : k ≤ l)
    (h : (2 : ℝ)^i + 2^j = 2^k + 2^l) : i = k ∧ j = l := by
  have hj : j = l := by
    rcases lt_trichotomy j l with hlt | heq | hgt
    · have hd := dyad_dom hlt
      have hle := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi
      have hp : (0 : ℝ) < 2^k := by positivity
      linarith
    · exact heq
    · have hd := dyad_dom hgt
      have hle := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk
      have hp : (0 : ℝ) < 2^i := by positivity
      linarith
  subst l
  exact ⟨(pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective (add_right_cancel h), rfl⟩

private theorem unique_dyads {i j k l : ℕ} (h : (2 : ℝ)^i + 2^j = 2^k + 2^l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rcases le_total i j with hij | hji <;> rcases le_total k l with hkl | hlk
  · exact Or.inl (sorted_dyads hij hkl h)
  · exact Or.inr (sorted_dyads hij hlk (by linarith))
  · exact Or.inr (sorted_dyads hji hkl (by linarith)).symm
  · exact Or.inl (sorted_dyads hji hlk (by linarith)).symm

private abbrev size (t : ℕ) := Fintype.card (Bool × Fin t)

private def exponent : Sites t → ℕ
  | none => size t + 1
  | some a => (Fintype.equivFin _ a).val

private theorem exp_lt (a : Bool × Fin t) : exponent (some a) < size t :=
  (Fintype.equivFin _ a).isLt

private theorem exp_inj : Function.Injective (exponent (t := t)) := by
  intro a b h
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b =>
      have hb := exp_lt b
      change size t + 1 = exponent (some b) at h
      omega
  | some a =>
    cases b with
    | none =>
      have ha := exp_lt a
      change exponent (some a) = size t + 1 at h
      omega
    | some b =>
      exact congrArg some ((Fintype.equivFin _).injective (Fin.ext h))

private def offset (δ : ℝ) (i : Sites t) : ℝ :=
  (δ / 2^size t) * 2^exponent i

private theorem offset_out (t : ℕ) (δ : ℝ) : offset (t := t) δ none = 2 * δ := by
  unfold offset exponent
  rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ (by positivity), mul_comm]

private theorem offset_core {δ : ℝ} (hd : 0 < δ) (a : Bool × Fin t) :
    0 < offset δ (some a) ∧ offset δ (some a) < δ := by
  unfold offset
  refine ⟨by positivity, ?_⟩
  calc
    _ < (δ / 2^size t) * 2^size t :=
      mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by norm_num) (exp_lt a)) (by positivity)
    _ = δ := div_mul_cancel₀ _ (by positivity)

private theorem offset_range {δ : ℝ} (hd : 0 < δ) (i : Sites t) :
    0 < offset δ i ∧ offset δ i ≤ 2 * δ := by
  cases i with
  | none => rw [offset_out]; exact ⟨by positivity, le_rfl⟩
  | some a =>
    obtain ⟨ha, hb⟩ := offset_core hd a
    exact ⟨ha, by linarith⟩

private def group : Sites t → ℕ
  | none => 2
  | some a => if a.1 then 0 else 1

private def point (δ : ℝ) (i : Sites t) : ℝ :=
  group i * (1/2 - δ) + offset δ i

private theorem point_out (t : ℕ) (δ : ℝ) : point (t := t) δ none = 1 := by
  simp only [point, group, Nat.cast_ofNat, offset_out]
  ring

/-- Different total group indices give disjoint ranges of pair sums. -/
private theorem sums_lt {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/20)
    (i j k l : Sites t) (h : group i + group j < group k + group l) :
    point δ i + point δ j < point δ k + point δ l := by
  have hr : (group i : ℝ) + group j + 1 ≤ group k + (group l : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt h)
  have hm := mul_le_mul_of_nonneg_right hr (by linarith : (0 : ℝ) ≤ 1/2 - δ)
  unfold point
  linarith only [hm, hs, (offset_range hd i).2, (offset_range hd j).2,
    (offset_range hd k).1, (offset_range hd l).1]

private theorem unique_sums {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/20)
    (i j k l : Sites t) (h : point δ i + point δ j = point δ k + point δ l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  have hg : group i + group j = group k + group l := by
    rcases lt_trichotomy (group i + group j) (group k + group l) with hlt | heq | hgt
    · exact False.elim ((sums_lt hd hs i j k l hlt).ne h)
    · exact heq
    · exact False.elim ((sums_lt hd hs k l i j hgt).ne h.symm)
  have hr : (group i : ℝ) + group j = group k + (group l : ℝ) := by exact_mod_cast hg
  have ho : offset δ i + offset δ j = offset δ k + offset δ l := by
    unfold point at h
    linarith only [h, congrArg (fun a : ℝ => a * (1/2 - δ)) hr]
  unfold offset at ho
  rw [← mul_add, ← mul_add] at ho
  have hp : 0 < δ / 2^size t := by positivity
  rcases unique_dyads (mul_left_cancel₀ hp.ne' ho) with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact Or.inl ⟨exp_inj hi, exp_inj hj⟩
  · exact Or.inr ⟨exp_inj hi, exp_inj hj⟩

private theorem point_strict (t : ℕ) {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/20) :
    StrictEdges (point (t := t) δ) := by
  constructor
  · intro i j h
    exact (unique_sums hd hs i i j j (by rw [h])).elim And.left And.left
  · intro i j k l hij _ h
    unfold line at h
    rcases abs_eq_abs.mp h with heq | heq
    · rcases unique_sums hd hs i l k j (by linarith) with h' | h'
      · exact Or.inl ⟨h'.1, h'.2.symm⟩
      · exact False.elim (hij h'.1)
    · rcases unique_sums hd hs i k l j (by linarith) with h' | h'
      · exact Or.inr ⟨h'.1, h'.2.symm⟩
      · exact False.elim (hij h'.1)

private theorem core_range {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/20) (a : Bool × Fin t) :
    0 < point δ (some a) ∧ point δ (some a) < 1/2 ∧
      |point δ (some a) - left t (some a)| ≤ δ := by
  obtain ⟨ha, hb⟩ := offset_core hd a
  rcases a with ⟨b, i⟩
  cases b <;> simp only [point, group, left, Bool.false_eq_true, if_false, if_true,
    Nat.cast_zero, Nat.cast_one, abs_le] <;>
    (refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith)

/-- The second instance shrinks all core positions and fixes the outlier. -/
private def shrunk (δ : ℝ) : Sites t → ℝ
  | none => 1
  | some a => δ * point δ (some a)

/-- All core distances are below 1/2 and all outlier distances above.
Consequently the same strictly increasing map carries every distance
from the first instance to the second. -/
private def transform (δ z : ℝ) : ℝ :=
  if z < 1/2 then δ * z else 1 - δ * (1 - z)

private theorem increasing {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/20) :
    StrictMono (transform δ) := by
  intro a b h
  unfold transform
  split_ifs with ha hb hc
  · exact mul_lt_mul_of_pos_left h hd
  · have h₁ := mul_lt_mul_of_pos_left ha hd
    have h₂ := mul_le_mul_of_nonneg_left (le_of_not_gt hb) hd.le
    linarith
  · exact False.elim (ha (h.trans hc))
  · linarith [mul_lt_mul_of_pos_left h hd]

private theorem outer_line {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/20) (a : Bool × Fin t) :
    line (shrunk δ) none (some a) = transform δ (line (point δ) none (some a)) := by
  have ha := (core_range hd hs a).2.1
  have hb := mul_lt_mul_of_pos_left ha hd
  simp only [line, shrunk, point_out, transform]
  rw [abs_of_pos (by linarith : 0 < 1 - point δ (some a)),
      abs_of_pos (by linarith : 0 < 1 - δ * point δ (some a)),
      if_neg (by linarith : ¬ 1 - point δ (some a) < 1/2)]
  ring

private theorem line_eq {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/20) (i j : Sites t) :
    line (shrunk δ) i j = transform δ (line (point δ) i j) := by
  cases i with
  | none =>
    cases j with
    | none => simp [line, transform]
    | some b => exact outer_line hd hs b
  | some a =>
    cases j with
    | none =>
      unfold line
      rw [abs_sub_comm, abs_sub_comm (point δ (some a))]
      exact outer_line hd hs a
    | some b =>
      obtain ⟨ha, ha', _⟩ := core_range hd hs a
      obtain ⟨hb, hb', _⟩ := core_range hd hs b
      have h : |point δ (some a) - point δ (some b)| < 1/2 :=
        abs_lt.mpr ⟨by linarith, by linarith⟩
      simp only [line, shrunk, transform, if_pos h, ← mul_sub, abs_mul, abs_of_pos hd]

private theorem shrunk_strict (t : ℕ) {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/20) :
    StrictEdges (shrunk (t := t) δ) := by
  have hs₁ := point_strict t hd hs
  have transfer : ∀ i j k l : Sites t, line (shrunk δ) i j = line (shrunk δ) k l →
      line (point δ) i j = line (point δ) k l := by
    intro i j k l h
    rw [line_eq hd hs, line_eq hd hs] at h
    exact (increasing hd hs).injective h
  constructor
  · intro i j h
    have he := transfer i j j j (by simp [line, h])
    exact hs₁.1 (by simpa [line, sub_eq_zero] using he)
  · intro i j k l hij hkl h
    exact hs₁.2 i j k l hij hkl (transfer i j k l h)

end LineConstruction

open LineConstruction in
/-- Strict line metrics with one common global edge order can approach both
limiting instances arbitrarily closely. -/
theorem geometry (t : ℕ) (_ht : 2 ≤ t) (ε : ℝ) (he : 0 < ε) :
    ∃ x y : Sites t → ℝ, StrictEdges x ∧ StrictEdges y ∧ SameOrder x y ∧
      (∀ i, |x i - left t i| ≤ ε) ∧ (∀ i, |y i - right t i| ≤ ε) := by
  let δ := min ε (1/20)
  have hd : 0 < δ := lt_min he (by norm_num)
  have hs : δ ≤ 1/20 := min_le_right _ _
  have hε : δ ≤ ε := min_le_left _ _
  refine ⟨point δ, shrunk δ, point_strict t hd hs, shrunk_strict t hd hs, ?_, ?_, ?_⟩
  · intro i j k l
    rw [line_eq hd hs, line_eq hd hs, (increasing hd hs).le_iff_le]
  · rintro (_ | a)
    · simpa [point_out, left] using he.le
    · exact (core_range hd hs a).2.2.trans hε
  · rintro (_ | a)
    · simpa [shrunk, right] using he.le
    · obtain ⟨ha, hb, _⟩ := core_range hd hs a
      simp only [shrunk, right, sub_zero, abs_of_pos (mul_pos hd ha)]
      linarith [mul_lt_mul_of_pos_left hb hd]

end OrdinalMaxCut
end

namespace OrdinalMaxCut
open scoped BigOperators Classical
variable {t : ℕ}

/-- A directed crossing and its symmetrization. -/
private def stepEdge (u v : Bool) : ℝ := if u = true ∧ v = false then 1 else 0

private noncomputable def splitEdge (u v : Bool) : ℝ := stepEdge u v + stepEdge v u

private lemma stepEdge_mul (u v : Bool) (d : ℝ) :
    (if u = true ∧ v = false then d else 0) = d * stepEdge u v := by
  simp [stepEdge, mul_ite]

/-- The outlier and the two groups occupy three sites in each limiting instance. -/
private lemma clusters (a : Sites t → Bool) (x : Sites t → ℝ) (o u v : ℝ)
    (ho : x none = o)
    (hu : ∀ i, x (some (true,i)) = u)
    (hv : ∀ i, x (some (false,i)) = v) :
    cut (line x) a =
      |o-u| * (∑ i, splitEdge (a none) (a (some (true,i)))) +
      |o-v| * (∑ j, splitEdge (a none) (a (some (false,j)))) +
      |u-v| * (∑ i, ∑ j, splitEdge (a (some (true,i))) (a (some (false,j)))) := by
  unfold cut line
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, ho, hu, hv,
    sub_self, abs_zero, stepEdge_mul, zero_mul, add_zero, zero_add, Finset.sum_const_zero,
    Finset.sum_add_distrib, ← Finset.mul_sum, splitEdge, abs_sub_comm v u, abs_sub_comm u o,
    abs_sub_comm v o]
  rw [show (∑ j, ∑ i, stepEdge (a (some (false,j))) (a (some (true,i)))) =
           (∑ i, ∑ j, stepEdge (a (some (false,j))) (a (some (true,i)))) from Finset.sum_comm]
  ring

private lemma triangle (o u v : Bool) :
    splitEdge o u + splitEdge o v + splitEdge u v ≤ 2 := by
  cases o <;> cases u <;> cases v <;> norm_num [splitEdge, stepEdge]

private lemma single (o u : Bool) : splitEdge o u ≤ 1 := by
  cases o <;> cases u <;> norm_num [splitEdge, stepEdge]

/-- The combined edge weights decompose into one triangle per cross-group pair
and an extra edge from each member of the first group to the outlier. -/
theorem triangle_bound (t : ℕ) (_ht : 2 ≤ t) (a : Sites t → Bool) :
    2 * cut (line (left t)) a + ((t : ℝ) - 1) * cut (line (right t)) a ≤
      (t : ℝ) * (2*t + 1) := by
  rw [clusters a (left t) 1 0 (1/2) rfl (fun _ => rfl) (fun _ => rfl),
      clusters a (right t) 1 0 0 rfl (fun _ => rfl) (fun _ => rfl)]
  let u (i : Fin t) := a (some (true,i))
  let v (j : Fin t) := a (some (false,j))
  have tri : (∑ i, ∑ j, (splitEdge (a none) (u i) + splitEdge (a none) (v j) +
      splitEdge (u i) (v j))) ≤ ∑ _i : Fin t, ∑ _j : Fin t, (2 : ℝ) :=
    Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => triangle _ _ _
  have extra : (∑ i, splitEdge (a none) (u i)) ≤ ∑ _i : Fin t, (1 : ℝ) :=
    Finset.sum_le_sum fun i _ => single _ _
  simp only [u, v, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at tri extra
  norm_num [abs_div]
  linarith only [tri, extra]

theorem left_bench (t : ℕ) (_ht : 2 ≤ t) :
    ∃ a, cut (line (left t)) a = (t : ℝ) * (t+2) / 2 := by
  refine ⟨fun s => match s with | none => false | some (b, _) => b, ?_⟩
  rw [clusters _ (left t) 1 0 (1/2) rfl (fun _ => rfl) (fun _ => rfl)]
  norm_num [splitEdge, stepEdge, abs_div]
  ring

theorem right_bench (t : ℕ) (_ht : 2 ≤ t) :
    ∃ a, cut (line (right t)) a = 2 * (t : ℝ) := by
  refine ⟨fun s => s.isSome, ?_⟩
  rw [clusters _ (right t) 1 0 0 rfl (fun _ => rfl) (fun _ => rfl)]
  norm_num [splitEdge, stepEdge, abs_div]
  ring

end OrdinalMaxCut

noncomputable section
namespace OrdinalMaxCut
open scoped Classical
variable {t : ℕ}

/-! ## The perturbation bound is uniform over cuts and lotteries. -/

def sensitivity (t : ℕ) : ℝ := 2 * (Fintype.card (Sites t) : ℝ)^2

private lemma cut_error (x y : Sites t → ℝ) (ε : ℝ) (he : 0 < ε)
    (hxy : ∀ i, |x i - y i| ≤ ε) (a : Sites t → Bool) :
    cut (line x) a ≤ cut (line y) a + sensitivity t * ε := by
  have he' (i j : Sites t) : line x i j ≤ line y i j + 2 * ε := by
    have hi := abs_le.mp (hxy i)
    have hj := abs_le.mp (hxy j)
    exact abs_le.mpr (by
      unfold line
      constructor <;> linarith [le_abs_self (y i - y j), neg_le_abs (y i - y j)])
  unfold cut
  calc
    _ ≤ ∑ i, ∑ j, ((if a i = true ∧ a j = false then line y i j else 0) + 2 * ε) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      split
      · exact he' i j
      · linarith
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, sensitivity]
      ring

/-- A lottery over oriented cuts. Allowing constant assignments strengthens the bound. -/
structure Lottery (V : Type) [Fintype V] [DecidableEq V] where
  w : (V → Bool) → ℝ
  nn : ∀ a, 0 ≤ w a
  total : ∑ a, w a = 1

def expected (p : Lottery (Sites t)) (x : Sites t → ℝ) : ℝ :=
  ∑ a, p.w a * cut (line x) a

private lemma expected_error (x y : Sites t → ℝ) (ε : ℝ) (he : 0 < ε)
    (hxy : ∀ i, |x i - y i| ≤ ε) (p : Lottery (Sites t)) :
    expected p x ≤ expected p y + sensitivity t * ε := by
  calc
    _ ≤ ∑ a, p.w a * (cut (line y) a + sensitivity t * ε) :=
      Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (cut_error x y ε he hxy a) (p.nn a)
    _ = _ := by
      simp only [expected, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [p.total, one_mul]

private lemma lottery_bound (t : ℕ) (ht : 2 ≤ t) (p : Lottery (Sites t)) :
    2 * expected p (left t) + ((t : ℝ) - 1) * expected p (right t) ≤
      (t : ℝ) * (2*t + 1) := by
  unfold expected
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ a, p.w a * ((t : ℝ) * (2*t + 1)) := by
      refine Finset.sum_le_sum fun a _ => ?_
      have h := mul_le_mul_of_nonneg_left (triangle_bound t ht a) (p.nn a)
      linarith
    _ = _ := by rw [← Finset.sum_mul, p.total, one_mul]

/-- Transfer a putative guarantee on a strict perturbation to a benchmark
on the limiting instance. The additive loss is independent of the lottery. -/
lemma transfer (x y : Sites t → ℝ) (ε : ℝ) (he : 0 < ε)
    (hxy : ∀ i, |x i - y i| ≤ ε) (p : Lottery (Sites t)) (D : ℝ) (hD : 0 ≤ D)
    (hg : ∀ a, cut (line x) a ≤ D * expected p x) (a : Sites t → Bool) :
    cut (line y) a ≤ D * expected p y + (D + 1) * sensitivity t * ε := by
  have hyx (i : Sites t) : |y i - x i| ≤ ε := by rw [abs_sub_comm]; exact hxy i
  have h := mul_le_mul_of_nonneg_left (expected_error x y ε he hxy p) hD
  linarith [hg a, cut_error y x ε he hyx a]

/-- For any factor D below 3t/(2t+1), two strict line instances have
one common global edge order. Every lottery fails on at least one of them. -/
theorem indistinguishable_pair (t : ℕ) (ht : 2 ≤ t) (D : ℝ) (hD : 0 ≤ D)
    (hgap : D * (2*(t : ℝ) + 1) < 3*t) :
    ∃ x y : Sites t → ℝ, StrictEdges x ∧ StrictEdges y ∧ SameOrder x y ∧
      ∀ p : Lottery (Sites t), (∃ a, D * expected p x < cut (line x) a) ∨
        (∃ a, D * expected p y < cut (line y) a) := by
  have ht' : 2 ≤ (t : ℝ) := by exact_mod_cast ht
  let gap := (t : ℝ) * (3*t - D * (2*t + 1))
  have hgap' : 0 < gap := mul_pos (by linarith) (sub_pos.mpr hgap)
  let loss := ((t : ℝ)+1) * (D+1) * sensitivity t
  have hl : 0 ≤ loss := by unfold loss sensitivity; positivity
  let ε := gap / (loss + 1)
  have he : 0 < ε := div_pos hgap' (by linarith)
  have small : loss * ε < gap := by
    have h : (loss + 1) * ε = gap := mul_div_cancel₀ _ (by linarith : loss + 1 ≠ 0)
    linarith
  obtain ⟨x,y,hx,hy,ho,hx',hy'⟩ := geometry t ht ε he
  refine ⟨x,y,hx,hy,ho,?_⟩
  intro p
  by_contra! hb
  obtain ⟨a,ha⟩ := left_bench t ht
  obtain ⟨b,hb'⟩ := right_bench t ht
  have h₁ := transfer x (left t) ε he hx' p D hD hb.1 a
  have h₂ := transfer y (right t) ε he hy' p D hD hb.2 b
  rw [ha] at h₁
  rw [hb'] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ (t : ℝ)-1)
  have h₄ := mul_le_mul_of_nonneg_left (lottery_bound t ht p) hD
  unfold gap loss at small
  linarith only [h₁, h₃, h₄, small]

/-- Universal randomized lower bound. The lottery may use even the strict
global order of all edge lengths. All cuts are available as benchmarks. -/
theorem maxcut_lower (D : ℝ) (hD : 0 ≤ D) (hsmall : D < 3/2) :
    ∃ (t : ℕ) (x y : Sites t → ℝ), 2 ≤ t ∧ StrictEdges x ∧ StrictEdges y ∧
      SameOrder x y ∧ ∀ p : Lottery (Sites t),
        (∃ a, D * expected p x < cut (line x) a) ∨
        (∃ a, D * expected p y < cut (line y) a) := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max 2 (D / (3 - 2*D)))
  obtain ⟨ht₀,ht₁⟩ := max_lt_iff.mp ht
  have ht' : 2 ≤ t := by exact_mod_cast ht₀.le
  have gap : D * (2*(t : ℝ)+1) < 3*t := by
    linarith [(div_lt_iff₀ (by linarith : 0 < 3 - 2*D)).mp ht₁]
  obtain ⟨x,y,hx,hy,hs,h⟩ := indistinguishable_pair t ht' D hD gap
  exact ⟨t,x,y,ht',hx,hy,hs,h⟩

end OrdinalMaxCut
end

noncomputable section
namespace OrdinalMaxCut

theorem sites_card (t : ℕ) : Fintype.card (Sites t) = 2*t + 1 := by
  simp [Sites, Fintype.card_option, Fintype.card_prod]

/-- Only edges incident to the outlier contribute in the collapsed instance.
Counting both endpoint contributions overcounts only its self-pair. -/
theorem star_score (t : ℕ) (q : Sites t → ℝ) (hq : ∀ v, 0 ≤ q v ∧ q v ≤ 1)
    (hm : (∑ v, q v) = (Fintype.card (Sites t) : ℝ) * (23/65)) :
    score (line (right t)) q ≤ (Fintype.card (Sites t) : ℝ) * (42/65) := by
  have hh : 0 ≤ q none * (1 - q none) :=
    mul_nonneg (hq none).1 (sub_nonneg.mpr (hq none).2)
  have h : score (line (right t)) q ≤
      ∑ i, ∑ j, ((if i = none then q none * (1 - q j) else 0) +
        (if j = none then q i * (1 - q none) else 0)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    cases i <;> cases j <;> simp [line, right]
    linarith
  simp_rw [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, ← Finset.mul_sum,
    ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, hm] at h
  have hn : 0 ≤ (Fintype.card (Sites t) : ℝ) * (1 - q none) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (hq none).2)
  linarith only [h, hn]

end OrdinalMaxCut
end

noncomputable section
namespace OrdinalMaxCut

/-- A single strict line metric witnesses failure of every lottery giving the
collapsed star at most 42n/65. Both the metric and cut are fixed before
the lottery is chosen. -/
theorem star_sharp (D : ℝ) (hD : 0 ≤ D) (hsmall : D < 65/42) :
    ∃ (t : ℕ) (x : Sites t → ℝ) (a : Sites t → Bool), 3 ≤ t ∧ StrictEdges x ∧
      ∀ p : Lottery (Sites t), expected p (right t) ≤
        (Fintype.card (Sites t) : ℝ) * (42/65) → D * expected p x < cut (line x) a := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max 3 (42 * D / (2 * (65 - 42 * D))))
  obtain ⟨ht₀,ht₁⟩ := max_lt_iff.mp ht
  have ht' : 3 ≤ t := by exact_mod_cast ht₀.le
  let bound := (Fintype.card (Sites t) : ℝ) * (42/65)
  let gap := 2 * (t : ℝ) - D * bound
  have hgap : 0 < gap := by
    unfold gap bound
    rw [sites_card]
    push_cast
    linarith only [(div_lt_iff₀ (by linarith : 0 < 2 * (65 - 42 * D))).mp ht₁]
  let loss := (D + 1) * sensitivity t
  have hl : 0 ≤ loss := by unfold loss sensitivity; positivity
  let ε := gap / (loss + 1)
  have he : 0 < ε := div_pos hgap (by linarith)
  have small : loss * ε < gap := by
    have h : (loss + 1) * ε = gap := mul_div_cancel₀ _ (by linarith : loss + 1 ≠ 0)
    linarith
  obtain ⟨_, x, _, hx, _, _, hx'⟩ := geometry t (by omega) ε he
  obtain ⟨b,hb⟩ := right_bench t (by omega)
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (cut (line x)) Finset.univ_nonempty
  refine ⟨t,x,a,ht',hx,?_⟩
  intro p hp
  by_contra! h
  have hc := transfer x (right t) ε he hx' p D hD
    (fun c => (ha c (Finset.mem_univ _)).trans h) b
  rw [hb] at hc
  change expected p (right t) ≤ bound at hp
  unfold gap loss at small
  linarith only [small, hc, mul_le_mul_of_nonneg_left hp hD]

end OrdinalMaxCut
end

/-! Existence of a stationary distribution for every finite Markov chain.
Minimize the squared stationarity error on the simplex. At any point of
positive error, mixing towards a vertex of minimum residual gives a strict
improvement. No assumptions on communication between states are required. -/

namespace OrdinalMaxCut
open Finset

private theorem decrease_error {A B M : ℝ}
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

/-- A nonnegative row-stochastic matrix has a stationary probability vector. -/
theorem stationary_exists {V : Type} [Fintype V] [Nonempty V] (K : V → V → ℝ)
    (hn : ∀ i j, 0 ≤ K i j) (ht : ∀ i, ∑ j, K i j = 1) :
    ∃ π : V → ℝ, (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧
      ∀ j, (∑ i, π i * K i j) = π j := by
  classical
  let D (i j : V) := (if i = j then 1 else 0) - K i j
  let r (p : V → ℝ) (j : V) := ∑ i, p i * D i j
  let F (p : V → ℝ) := ∑ j, r p j ^ 2
  have hF : Continuous F := by
    refine continuous_finset_sum _ fun j _ => Continuous.pow ?_ 2
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul continuous_const
  have hne : (stdSimplex ℝ V).Nonempty :=
    ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary V)⟩
  obtain ⟨p, hp, hmin⟩ := (isCompact_stdSimplex V).exists_isMinOn hne hF.continuousOn
  refine ⟨p, hp.1, hp.2, ?_⟩
  intro k
  by_cases h : r p k = 0
  · symm
    simpa [r, D, mul_sub, sum_sub_distrib, mul_ite, sub_eq_zero] using h
  exfalso
  have hA : 0 < F p :=
    (sq_pos_of_ne_zero h).trans_le
      (single_le_sum (f := fun j => r p j ^ 2) (fun j _ => sq_nonneg _) (mem_univ k))
  obtain ⟨i, _, hi⟩ := exists_min_image univ (r p) univ_nonempty
  have hM : (∑ j, r p j * D i j) ≤ 0 := by
    simp only [D, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
      sum_ite_eq, mem_univ, if_true, sub_nonpos]
    calc
      r p i = ∑ j, r p i * K i j := by rw [← mul_sum, ht, mul_one]
      _ ≤ ∑ j, r p j * K i j := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hi j hj) (hn i j)
  have hB : 0 ≤ ∑ j, D i j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨t, ht₀, ht₁, hbetter⟩ := decrease_error hA hB hM
  let q := (1 - t) • p + t • (fun j : V => if i = j then (1 : ℝ) else 0)
  have hq : q ∈ stdSimplex ℝ V :=
    convex_stdSimplex ℝ V hp (ite_eq_mem_stdSimplex ℝ i) ht₁ ht₀ (sub_add_cancel _ _)
  have hr (j : V) : r q j = (1 - t) * r p j + t * D i j := by
    simp only [r, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      sum_add_distrib, ← mul_sum]
    simp [ite_mul]
  have hu : F q = (1 - t) ^ 2 * F p +
      (2 * (1 - t) * t) * (∑ j, r p j * D i j) + t ^ 2 * (∑ j, D i j ^ 2) := by
    unfold F
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hr]
    ring
  exact (not_lt_of_ge (isMinOn_iff.mp hmin q hq)) (hu.trans_lt hbetter)

end OrdinalMaxCut

/-!
# Four rank intervals for the 65/42 rule

The input w p v i is the fraction of the rank slot of v in row p that lies
in interval i, with interval zero farthest. Only the two sets of marginals
and nonnegativity are used here. We prove the numerical properties of the
rule and a pointwise bound for any stationary law of its transition kernel.
-/

noncomputable section
namespace OrdinalMaxCut

def tau65 (i : Fin 4) : ℝ :=
  if i.val = 0 then 253/1600 else if i.val = 1 then 71/320 else
  if i.val = 2 then 11339/62400 else 27349/62400

def h65 (i : Fin 4) : ℝ :=
  if i.val = 0 then 1 else if i.val = 1 then 23/40 else if i.val = 2 then 3/8 else 0

def k65 (i : Fin 4) : ℝ :=
  if i.val = 0 then 1/2 else if i.val = 1 then 77/50 else
  if i.val = 2 then 163/100 else 1766263/2734900

theorem tau65_pos (i : Fin 4) : 0 < tau65 i := by
  fin_cases i <;> norm_num [tau65]

theorem tau65_total : ∑ i, tau65 i = 1 := by
  norm_num [Fin.sum_univ_four, tau65, Fin.coe_ofNat_eq_mod,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]

theorem h65_bounds (i : Fin 4) : 0 ≤ h65 i ∧ h65 i ≤ 1 := by
  fin_cases i <;> norm_num [h65]

theorem k65_bounds (i : Fin 4) : 1/2 ≤ k65 i ∧ k65 i ≤ 163/100 := by
  fin_cases i <;> norm_num [k65]

theorem h65_total : ∑ i, tau65 i * h65 i = 23/65 := by
  norm_num [Fin.sum_univ_four, tau65, h65, Fin.coe_ofNat_eq_mod,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]

theorem k65_total : ∑ i, tau65 i * k65 i = 1 := by
  norm_num [Fin.sum_univ_four, tau65, k65, Fin.coe_ofNat_eq_mod,
    show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]

theorem h65_farthest : 1/8 ≤ tau65 0 ∧ h65 0 = 1 := by
  norm_num [tau65, h65]

variable {V : Type} [Fintype V]

/-- Marginals of the overlap fractions, measured in units of one rank slot. -/
structure Overlaps65 (w : V → V → Fin 4 → ℝ) : Prop where
  nn : ∀ p v i, 0 ≤ w p v i
  row : ∀ p v, ∑ i, w p v i = 1
  col : ∀ p i, ∑ v, w p v i = (Fintype.card V : ℝ) * tau65 i

/-- Conditional probability that the pivot p selects vertex v. -/
def select65 (w : V → V → Fin 4 → ℝ) (p v : V) : ℝ :=
  ∑ i, w p v i * h65 i

/-- The stationary pivot kernel, including the uniform restart. -/
def kernel65 (w : V → V → Fin 4 → ℝ) (p v : V) : ℝ :=
  (∑ i, w p v i * k65 i) / (Fintype.card V : ℝ)

variable {w : V → V → Fin 4 → ℝ}

private theorem mix65_bounds (hw : Overlaps65 w) (p v : V)
    {g : Fin 4 → ℝ} {l r : ℝ} (hg : ∀ i, l ≤ g i ∧ g i ≤ r) :
    l ≤ ∑ i, w p v i * g i ∧ ∑ i, w p v i * g i ≤ r := by
  constructor
  · calc
      l = ∑ i, w p v i * l := by rw [← Finset.sum_mul, hw.row, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hg i).1 (hw.nn p v i)
  · calc
      _ ≤ ∑ i, w p v i * r := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hg i).2 (hw.nn p v i)
      _ = r := by rw [← Finset.sum_mul, hw.row, one_mul]

private theorem mix65_total (hw : Overlaps65 w) (p : V) (g : Fin 4 → ℝ) :
    ∑ v, ∑ i, w p v i * g i =
      (Fintype.card V : ℝ) * ∑ i, tau65 i * g i := by
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← Finset.sum_mul, hw.col, mul_assoc]

theorem select65_bounds (hw : Overlaps65 w) (p v : V) :
    0 ≤ select65 w p v ∧ select65 w p v ≤ 1 :=
  mix65_bounds hw p v h65_bounds

theorem select65_mass (hw : Overlaps65 w) (p : V) :
    ∑ v, select65 w p v = (Fintype.card V : ℝ) * (23/65) := by
  unfold select65
  rw [mix65_total hw, h65_total]

theorem kernel65_nn (hw : Overlaps65 w) (p v : V) : 0 ≤ kernel65 w p v := by
  have lo := (mix65_bounds hw p v k65_bounds).1
  exact div_nonneg (le_trans (by norm_num) lo) (by positivity)

theorem kernel65_bounds (hw : Overlaps65 w) (p v : V) :
    (1/2) / (Fintype.card V : ℝ) ≤ kernel65 w p v ∧
      kernel65 w p v ≤ (163/100) / (Fintype.card V : ℝ) := by
  obtain ⟨lo, hi⟩ := mix65_bounds hw p v k65_bounds
  exact ⟨div_le_div_of_nonneg_right lo (by positivity),
    div_le_div_of_nonneg_right hi (by positivity)⟩

variable [Nonempty V]

theorem kernel65_mass (hw : Overlaps65 w) (p : V) :
    ∑ v, kernel65 w p v = 1 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  unfold kernel65
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [mix65_total hw, k65_total, mul_one, mul_inv_cancel₀ hn]

/-- The stationary distribution satisfies the pivot bound used for small cuts. -/
theorem pivot65_bound (hw : Overlaps65 w) (π : V → ℝ)
    (hn : ∀ p, 0 ≤ π p) (hm : ∑ p, π p = 1)
    (hs : ∀ v, ∑ p, π p * kernel65 w p v = π v) (v : V) :
    π v ≤ 9 / (5 * (Fintype.card V : ℝ)) := by
  calc
    π v = ∑ p, π p * kernel65 w p v := (hs v).symm
    _ ≤ ∑ p, π p * ((163/100) / (Fintype.card V : ℝ)) :=
      Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (kernel65_bounds hw p v).2 (hn p)
    _ = (163/100) / (Fintype.card V : ℝ) := by
      rw [← Finset.sum_mul, hm, one_mul]
    _ ≤ _ := by
      have hp : 0 < (Fintype.card V : ℝ) := by positivity
      apply (div_le_div_iff₀ hp (by positivity)).mpr
      linarith

end OrdinalMaxCut
end

noncomputable section
namespace OrdinalMaxCut

variable {V : Type} [Fintype V]

def mass (A : V → ℝ) := ∑ i, A i
def distTo (d : V → V → ℝ) (B : V → ℝ) (i : V) := ∑ j, B j * d i j
def cost (d : V → V → ℝ) (A B : V → ℝ) := ∑ i, A i * distTo d B i
def miss (d : V → V → ℝ) (A B q : V → ℝ) :=
  cost d (fun i => A i * (1-q i)) B

structure MetricData (d : V → V → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ d i j
  sy : ∀ i j, d i j = d j i
  diag : ∀ i, d i i = 0
  tri : ∀ i j k, d i j ≤ d i k + d k j

structure Sides (A B : V → ℝ) : Prop where
  nnA : ∀ i, 0 ≤ A i
  nnB : ∀ i, 0 ≤ B i
  total : ∀ i, A i + B i = 1

def Ranked (w : V → V → Fin 4 → ℝ) (d : V → V → ℝ) : Prop :=
  ∀ p i j s t, s < t → 0 < w p i s → 0 < w p j t → d p j ≤ d p i

end OrdinalMaxCut
end

/-!
# From rankings to the four intervals

Distances are ordered farthest first. In units of one rank slot, the
intervals run from 0 to n. A slot may meet multiple intervals. The proof
of each marginal telescopes in the corresponding coordinate.
-/

noncomputable section
namespace OrdinalMaxCut

private def edge65 (n t : ℕ) : ℝ :=
  n * ∑ i ∈ Finset.range t, if h : i < 4 then tau65 ⟨i,h⟩ else 0

private lemma edge65_zero (n : ℕ) : edge65 n 0 = 0 := by
  simp [edge65]

private lemma edge65_end (n : ℕ) : edge65 n 4 = n := by
  unfold edge65
  rw [← Finset.sum_fin_eq_sum_range tau65, tau65_total, mul_one]

private lemma edge65_step (n : ℕ) (s : Fin 4) :
    edge65 n (s.val + 1) - edge65 n s.val = n * tau65 s := by
  unfold edge65
  rw [Finset.sum_range_succ, dif_pos s.isLt, mul_add, add_sub_cancel_left]

private lemma edge65_mono (n : ℕ) : Monotone (edge65 n) := by
  apply monotone_nat_of_le_succ
  intro t
  unfold edge65
  rw [Finset.sum_range_succ]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_add_of_nonneg_right
  split
  · exact (tau65_pos _).le
  · exact le_rfl

/-- Portion of rank slot [r,r+1] lying to the left of x. -/
private def prefix65 (r : ℕ) (x : ℝ) : ℝ :=
  min ((r+1 : ℕ) : ℝ) x - min (r : ℝ) x

private lemma prefix65_zero {r : ℕ} {x : ℝ} (h : x ≤ r) : prefix65 r x = 0 := by
  have h' : x ≤ ((r+1 : ℕ) : ℝ) := h.trans (Nat.cast_le.mpr (Nat.le_succ _))
  rw [prefix65, min_eq_right h', min_eq_right h, sub_self]

private lemma prefix65_full {r : ℕ} {x : ℝ} (h : ((r+1 : ℕ) : ℝ) ≤ x) :
    prefix65 r x = 1 := by
  have h' : (r : ℝ) ≤ x := (Nat.cast_le.mpr (Nat.le_succ _)).trans h
  rw [prefix65, min_eq_left h, min_eq_left h', Nat.cast_add, Nat.cast_one,
    add_sub_cancel_left]

private lemma prefix65_mono (r : ℕ) : Monotone (prefix65 r) := by
  intro x y h
  rcases le_total (r : ℝ) x with hx | hx
  · unfold prefix65
    rw [min_eq_left hx, min_eq_left (hx.trans h)]
    exact sub_le_sub (min_le_min_left _ h) le_rfl
  · rw [prefix65_zero hx]
    exact sub_nonneg.mpr (min_le_min_right _ (Nat.cast_le.mpr (Nat.le_succ _)))

variable {V : Type} [Fintype V]

/-- The fraction of vertex v's slot in stratum s of the ranking at pivot p. -/
def slots (rank : V → V ≃ Fin (Fintype.card V)) (p v : V) (s : Fin 4) : ℝ :=
  prefix65 (rank p v).val (edge65 (Fintype.card V) (s.val + 1)) -
  prefix65 (rank p v).val (edge65 (Fintype.card V) s.val)

private lemma prefix65_sum (r : V ≃ Fin (Fintype.card V)) (t : ℕ) (ht : t ≤ 4) :
    (∑ v, prefix65 (r v).val (edge65 (Fintype.card V) t)) =
      edge65 (Fintype.card V) t := by
  let n := Fintype.card V
  let x := edge65 n t
  have h0 : 0 ≤ x := (edge65_zero n) ▸ edge65_mono n (Nat.zero_le t)
  have hn : x ≤ (n : ℝ) := (edge65_end n) ▸ edge65_mono n ht
  rw [r.sum_comp (fun j => prefix65 j.val x),
    Fin.sum_univ_eq_sum_range (fun j => prefix65 j x)]
  unfold prefix65
  rw [Finset.sum_range_sub (fun i => min (i : ℝ) x), Nat.cast_zero,
    min_eq_left h0, min_eq_right hn, sub_zero]

theorem slots_ok (rank : V → V ≃ Fin (Fintype.card V)) :
    Overlaps65 (slots rank) := by
  constructor
  · intro p v s
    exact sub_nonneg.mpr (prefix65_mono _ (edge65_mono _ (Nat.le_succ _)))
  · intro p v
    let f := fun i => prefix65 (rank p v).val (edge65 (Fintype.card V) i)
    unfold slots
    rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i), Finset.sum_range_sub f]
    unfold f
    rw [edge65_end, edge65_zero, prefix65_zero (Nat.cast_nonneg _), sub_zero]
    exact prefix65_full (Nat.cast_le.mpr (rank p v).isLt)
  · intro p s
    unfold slots
    rw [Finset.sum_sub_distrib, prefix65_sum (rank p) _ s.isLt,
      prefix65_sum (rank p) _ s.isLt.le, edge65_step]

theorem slots_ranked (rank : V → V ≃ Fin (Fintype.card V)) (d : V → V → ℝ)
    (hr : ∀ p i j, rank p i ≤ rank p j → d p j ≤ d p i) :
    Ranked (slots rank) d := by
  intro p i j s t hst hi hj
  let n := Fintype.card V
  have hi' : ((rank p i).val : ℝ) < edge65 n (s.val + 1) := by
    by_contra! hu
    have hl := (edge65_mono n (Nat.le_succ s.val)).trans hu
    rw [slots, prefix65_zero hu, prefix65_zero hl, sub_self] at hi
    exact lt_irrefl _ hi
  have hj' : edge65 n t.val < (((rank p j).val + 1 : ℕ) : ℝ) := by
    by_contra! hl
    have hu := hl.trans (edge65_mono n (Nat.le_succ t.val))
    rw [slots, prefix65_full hu, prefix65_full hl, sub_self] at hj
    exact lt_irrefl _ hj
  have hlt := hi'.trans_le (edge65_mono n (show s.val + 1 ≤ t.val from hst))
  exact hr p i j (Nat.le_of_lt_succ (Nat.cast_lt.mp (hlt.trans hj')))

end OrdinalMaxCut
end

noncomputable section
namespace OrdinalMaxCut
variable {V : Type} [Fintype V] {d : V → V → ℝ} {A B X Y : V → ℝ}

lemma cost_nn (hd : MetricData d) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i) :
    0 ≤ cost d X Y := Finset.sum_nonneg fun i _ => mul_nonneg (hx i)
  (Finset.sum_nonneg fun j _ => mul_nonneg (hy j) (hd.nn i j))

lemma cost_flip (hd : MetricData d) (X Y : V → ℝ) : cost d X Y = cost d Y X := by
  unfold cost distTo
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hd.sy j i]
  ring

private lemma split_self_cost (d : V → V → ℝ) (he : ∀ i, B i = X i + Y i) :
    cost d B B = cost d X X + cost d X Y + cost d Y X + cost d Y Y := by
  unfold cost distTo
  simp only [he, add_mul, Finset.sum_add_distrib, mul_add, add_assoc]
  ring

lemma sides_total (hs : Sides A B) : mass A + mass B = (Fintype.card V : ℝ) := by
  unfold mass
  rw [← Finset.sum_add_distrib]
  simp [hs.total]

/-- Integrate d(i,j) ≤ d(i,k)+d(j,k) against X, X, Y. -/
private lemma through (hd : MetricData d) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (h : 0 < mass Y) (hxy : mass X ≤ 3 * mass Y) :
    cost d X X ≤ 6 * cost d X Y := by
  apply le_of_mul_le_mul_left _ h
  calc
    _ ≤ ∑ k, ∑ i, ∑ j, Y k * (X i * (X j * (d i k + d j k))) := by
      unfold mass cost distTo
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by simpa only [hd.sy k j] using hd.tri i j k) (hx j)) (hx i)) (hy k)
    _ = 2 * mass X * cost d Y X := by
      have aux (k : V) : (∑ i, ∑ j, X i * (X j * (d i k + d j k))) =
          2 * mass X * distTo d X k := by
        have pair (i j : V) : X i * (X j * (d i k + d j k)) =
            (X i * d k i) * X j + X i * (X j * d k j) := by
          rw [hd.sy i k, hd.sy j k]
          ring
        simp only [pair, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          mass, distTo]
        ring
      unfold cost
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [← Finset.mul_sum (a := Y k), aux]
      ring
    _ ≤ _ := by
      rw [cost_flip hd Y X]
      nlinarith [mul_le_mul_of_nonneg_right hxy (cost_nn hd hx hy)]

variable [Nonempty V]

theorem large_internal (hd : MetricData d) (hs : Sides A B)
    {q : V → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hm : mass q = (Fintype.card V : ℝ) * (23/65))
    (ha : 128 * mass A ≤ (Fintype.card V : ℝ)) :
    cost d B B ≤ 14 * cost d (fun i => B i * q i) (fun i => B i * (1-q i)) := by
  let X := fun i => B i * q i
  let Y := fun i => B i * (1-q i)
  have hx (i : V) : 0 ≤ X i := mul_nonneg (hs.nnB i) (hq i).1
  have hy (i : V) : 0 ≤ Y i := mul_nonneg (hs.nnB i) (sub_nonneg.mpr (hq i).2)
  have he (i : V) : B i = X i + Y i := by unfold X Y; ring
  have ht : mass A + mass B = (Fintype.card V : ℝ) := sides_total hs
  have hm' : mass B = mass X + mass Y := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => he i
  have hU : mass X ≤ mass q := Finset.sum_le_sum fun i _ =>
    mul_le_of_le_one_left (hq i).1 (by linarith [hs.total i, hs.nnA i])
  have hL : mass q ≤ mass A + mass X := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold X
    nlinarith [mul_le_of_le_one_right (hs.nnA i) (hq i).2,
      congrArg (fun r => r * q i) (hs.total i)]
  have hp : 0 < (Fintype.card V : ℝ) := by positivity
  have hn : 0 ≤ mass A := Finset.sum_nonneg fun i _ => hs.nnA i
  have h₁ := through hd hx hy (by linarith) (by linarith)
  have h₂ := through hd hy hx (by linarith) (by linarith)
  rw [cost_flip hd Y X] at h₂
  rw [split_self_cost d he, cost_flip hd Y X]
  change _ ≤ 14 * cost d X Y
  linarith only [h₁,h₂]

end OrdinalMaxCut
end

noncomputable section
namespace OrdinalMaxCut

variable {V : Type} [Fintype V] {d : V → V → ℝ} {A B : V → ℝ}
    {w : V → V → Fin 4 → ℝ}

private theorem overlap_zero_le (hw : Overlaps65 w) (p i : V) :
    w p i 0 ≤ 1 := by
  rw [← hw.row p i]
  exact Finset.single_le_sum (fun s _ => hw.nn p i s) (Finset.mem_univ _)

/-- At least n/9 units of the farthest interval belong to B. -/
private theorem far_B (hs : Sides A B) (hw : Overlaps65 w)
    (ha : 128 * mass A ≤ (Fintype.card V : ℝ)) (p : V) :
    (Fintype.card V : ℝ) / 9 ≤ ∑ j, B j * w p j 0 := by
  have h : (∑ j, w p j 0) ≤ mass A + ∑ j, B j * w p j 0 := by
    unfold mass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    calc
      w p j 0 = (A j + B j) * w p j 0 := by rw [hs.total, one_mul]
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add_right (mul_le_of_le_one_right (hs.nnA j) (overlap_zero_le hw p j)) _
  rw [hw.col] at h
  have hn : 0 ≤ (Fintype.card V : ℝ) := by positivity
  linarith only [h, ha, hn, mul_le_mul_of_nonneg_left h65_farthest.1 hn]

/-- A nonzero chance of missing i means that its slot extends past
the farthest interval. This includes fractional boundary slots. -/
private theorem reaches_later (hw : Overlaps65 w) (p i : V) (hi : select65 w p i < 1) :
    ∃ t : Fin 4, 0 < t ∧ 0 < w p i t := by
  by_contra! h
  have he : select65 w p i = 1 := by
    unfold select65
    rw [← hw.row p i]
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : t = 0
    · rw [ht, h65_farthest.2, mul_one]
    · have hp : 0 < t := Fin.pos_of_ne_zero ht
      rw [le_antisymm (h t hp) (hw.nn p i t), zero_mul]
  exact hi.ne he

private theorem missed_distance (hd : MetricData d) (hs : Sides A B)
    (hw : Overlaps65 w) (hr : Ranked w d)
    (ha : 128 * mass A ≤ (Fintype.card V : ℝ)) (p i : V) (hi : select65 w p i < 1) :
    distTo d B i ≤ 10 * distTo d B p := by
  obtain ⟨t, ht, hit⟩ := reaches_later hw p i hi
  have hfar : (Fintype.card V : ℝ) / 9 * d p i ≤ distTo d B p := by
    apply le_trans (mul_le_mul_of_nonneg_right (far_B hs hw ha p) (hd.nn p i))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hs.nnB j)
    rcases (hw.nn p j 0).eq_or_lt with hz | hj
    · rw [← hz, zero_mul]
      exact hd.nn p j
    · exact le_trans (mul_le_of_le_one_left (hd.nn p i) (overlap_zero_le hw p j))
        (hr p j i 0 t ht hj hit)
  calc
    distTo d B i ≤ ∑ j, (d p i + B j * d p j) := by
      apply Finset.sum_le_sum
      intro j _
      have hb : B j ≤ 1 := by linarith only [hs.total j, hs.nnA j]
      calc
        _ ≤ B j * (d i p + d p j) :=
          mul_le_mul_of_nonneg_left (hd.tri i j p) (hs.nnB j)
        _ ≤ _ := by
          rw [hd.sy i p, mul_add]
          exact add_le_add_right (mul_le_of_le_one_left (hd.nn p i) hb) _
    _ = (Fintype.card V : ℝ) * d p i + distTo d B p := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, distTo]
    _ ≤ _ := by linarith only [hfar]

/-- This bound holds for every pivot, including those in A. -/
theorem ranked_miss (hd : MetricData d) (hs : Sides A B) (hw : Overlaps65 w)
    (hr : Ranked w d) (ha : 128 * mass A ≤ (Fintype.card V : ℝ)) (p : V) :
    miss d A B (select65 w p) ≤ 10 * mass A * distTo d B p := by
  have hp : 0 ≤ distTo d B p := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hs.nnB j) (hd.nn p j)
  calc
    _ ≤ ∑ i, A i * (10 * distTo d B p) := by
      unfold miss cost
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hs.nnA i)
      obtain ⟨hlo, hhi⟩ := select65_bounds hw p i
      rcases hhi.eq_or_lt with he | hi
      · rw [he, sub_self, zero_mul]
        exact mul_nonneg (by norm_num) hp
      · have hnn : 0 ≤ distTo d B i := Finset.sum_nonneg fun j _ =>
          mul_nonneg (hs.nnB j) (hd.nn i j)
        exact le_trans (mul_le_of_le_one_left hnn (sub_le_self _ hlo))
          (missed_distance hd hs hw hr ha p i hi)
    _ = _ := by rw [← Finset.sum_mul, mass]; ring

end OrdinalMaxCut
end

/-! A lower bound for a single row when the comparator has a small side.
We keep the part of the reward inside B and charge the remaining losses
to the unselected part of A and the internal distances in B. -/

namespace OrdinalMaxCut
variable {V : Type} [Fintype V] {d : V → V → ℝ} {A B q : V → ℝ}

namespace TinyStep
open Finset

private theorem cost_nn (hd : MetricData d) {X Y : V → ℝ}
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ j, 0 ≤ Y j) :
    0 ≤ cost d X Y :=
  sum_nonneg fun i _ => mul_nonneg (hx i)
    (sum_nonneg fun j _ => mul_nonneg (hy j) (hd.nn i j))

private theorem cost_symm (hd : MetricData d) (X Y : V → ℝ) :
    cost d X Y = cost d Y X := by
  simp only [cost, distTo, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [hd.sy i j, mul_left_comm]

private theorem split_mass {Z X Y : V → ℝ} (h : ∀ i, Z i = X i + Y i) :
    mass Z = mass X + mass Y := by
  simp only [mass, h, sum_add_distrib]

private theorem split_cost {Z X Y : V → ℝ} (h : ∀ i, Z i = X i + Y i)
    (d : V → V → ℝ) (F : V → ℝ) : cost d Z F = cost d X F + cost d Y F := by
  simp only [cost, h, add_mul, sum_add_distrib]

private theorem split_cost_right (hd : MetricData d) {Z X Y : V → ℝ}
    (h : ∀ i, Z i = X i + Y i) (F : V → ℝ) :
    cost d F Z = cost d F X + cost d F Y := by
  rw [cost_symm hd F Z, split_cost h, cost_symm hd X F, cost_symm hd Y F]

/-- Average the triangle inequality through the mass B. -/
private theorem via_B (hd : MetricData d) (hb : ∀ i, 0 ≤ B i) {X Y : V → ℝ}
    (hx : ∀ i, 0 ≤ X i) (hy : ∀ j, 0 ≤ Y j) :
    mass B * cost d X Y ≥ mass Y * cost d X B - mass X * cost d Y B := by
  have hij (i j : V) : distTo d B i - distTo d B j ≤ mass B * d i j := by
    unfold distTo mass
    rw [← sum_sub_distrib, sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr (hd.tri i k j)) (hb k)
  have hi (i : V) : mass Y * distTo d B i - cost d Y B ≤ mass B * distTo d Y i := by
    change (∑ j, Y j) * distTo d B i - (∑ j, Y j * distTo d B j) ≤
      mass B * ∑ j, Y j * d i j
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_sub, mul_left_comm (mass B)]
    exact mul_le_mul_of_nonneg_left (hij i j) (hy j)
  change mass Y * (∑ i, X i * distTo d B i) - (∑ i, X i) * cost d Y B ≤
    mass B * ∑ i, X i * distTo d Y i
  rw [mul_sum, sum_mul, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm (mass Y), ← mul_sub, mul_left_comm (mass B)]
  exact mul_le_mul_of_nonneg_left (hi i) (hx i)

private theorem score_cost (d : V → V → ℝ) (q : V → ℝ) :
    score d q = cost d q (fun i => 1 - q i) := by
  simp only [score, cost, distTo, mul_sum, mul_assoc]
end TinyStep

variable [Nonempty V]

open TinyStep in
theorem tiny_row (hd : MetricData d) (hs : Sides A B)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (hm : mass q = (Fintype.card V : ℝ) * (23/65))
    (ha : 128 * mass A ≤ (Fintype.card V : ℝ)) :
    mass B * score d q ≥
      mass B * cost d (fun i => B i * q i) (fun i => B i * (1-q i)) +
      (Fintype.card V : ℝ) * (42/65) * cost d A B -
      (1/3) * (Fintype.card V : ℝ) * miss d A B q - mass A * cost d B B := by
  let S := fun i => 1 - q i
  let U := fun i => A i * q i
  let T := fun i => A i * S i
  let R := fun i => B i * q i
  let W := fun i => B i * S i
  have hS (i : V) : 0 ≤ S i := sub_nonneg.mpr (hq i).2
  have hU (i : V) : 0 ≤ U i := mul_nonneg (hs.nnA i) (hq i).1
  have hT (i : V) : 0 ≤ T i := mul_nonneg (hs.nnA i) (hS i)
  have hR (i : V) : 0 ≤ R i := mul_nonneg (hs.nnB i) (hq i).1
  have hW (i : V) : 0 ≤ W i := mul_nonneg (hs.nnB i) (hS i)
  have sA (i : V) : A i = U i + T i := by unfold U T S; ring
  have sB (i : V) : B i = R i + W i := by unfold R W S; ring
  have sq (i : V) : q i = U i + R i := by
    unfold U R
    rw [← add_mul, hs.total, one_mul]
  have ss (i : V) : S i = T i + W i := by
    unfold T W
    rw [← add_mul, hs.total, one_mul]
  have hscore : score d q = cost d U S + (cost d T R + cost d R W) := by
    rw [score_cost, split_cost sq, split_cost_right hd ss R, cost_symm hd R T]
  have hms : mass S = (Fintype.card V : ℝ) * (42/65) := by
    have htot : mass S + mass q = (Fintype.card V : ℝ) := by
      simp [mass, S, ← Finset.sum_add_distrib]
    linarith only [htot, hm]
  have hmr : mass R = (Fintype.card V : ℝ) * (23/65) - mass U := by
    linarith only [split_mass sq, hm]
  have hmu : mass U ≤ mass A := by
    rw [split_mass sA]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hT i)
  have hmt : mass T ≤ mass A := by
    rw [split_mass sA]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hU i)
  -- The two applications of the reversed triangle inequality.
  have h1 := via_B hd hs.nnB hU hS
  have h2 := via_B hd hs.nnB hT hR
  rw [hms, split_cost ss] at h1
  rw [hmr] at h2
  -- The coefficient of the missed mass is at most 1/3 after normalization.
  have hcoeff : (Fintype.card V : ℝ) * (19/65) + 2 * mass U ≤
      (1/3) * (Fintype.card V : ℝ) := by
    have hn : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    linarith only [ha, hmu, hn]
  have hmiss := mul_le_mul_of_nonneg_right hcoeff (cost_nn hd hT hs.nnB)
  have hWloss := mul_le_mul_of_nonneg_right hmu (cost_nn hd hW hs.nnB)
  have hRloss := mul_le_mul_of_nonneg_right hmt (cost_nn hd hR hs.nnB)
  change mass B * score d q ≥ mass B * cost d R W +
    (Fintype.card V : ℝ) * (42/65) * cost d A B -
    (1/3) * (Fintype.card V : ℝ) * cost d T B - mass A * cost d B B
  rw [hscore, split_cost sA, split_cost sB]
  linarith only [h1, h2, hmiss, hWloss, hRloss]

end OrdinalMaxCut

noncomputable section
namespace OrdinalMaxCut
variable {V : Type} [Fintype V] [Nonempty V] {d : V → V → ℝ}
  {A B : V → ℝ} {w : V → V → Fin 4 → ℝ}

private lemma miss_average (hd : MetricData d) (hs : Sides A B)
    (hw : Overlaps65 w) (hr : Ranked w d) (ha : 128 * mass A ≤ (Fintype.card V : ℝ))
    (π : V → ℝ) (hp : ∀ v, π v ≤ 9 / (5 * (Fintype.card V : ℝ))) :
    (Fintype.card V : ℝ) * (∑ p, π p * miss d A B (select65 w p)) ≤
      (9/5) * (mass A * cost d A B + 10 * mass A * cost d B B) := by
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ p, (9/5) * (A p * cost d A B + 10 * mass A * (B p * distTo d B p)) := by
      refine Finset.sum_le_sum fun p _ => ?_
      let Z := miss d A B (select65 w p)
      have h₀ : 0 ≤ Z := cost_nn hd (fun i =>
        mul_nonneg (hs.nnA i) (sub_nonneg.mpr (select65_bounds hw p i).2)) hs.nnB
      have hA : Z ≤ cost d A B := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ ?_
        · exact mul_le_of_le_one_right (hs.nnA i)
            (sub_le_self _ (select65_bounds hw p i).1)
        · exact Finset.sum_nonneg fun j _ => mul_nonneg (hs.nnB j) (hd.nn i j)
      have hB : Z ≤ 10 * mass A * distTo d B p := ranked_miss hd hs hw hr ha p
      have h₁ := mul_le_mul_of_nonneg_left hA (hs.nnA p)
      have h₂ := mul_le_mul_of_nonneg_left hB (hs.nnB p)
      have h₃ := congrArg (fun r => r * Z) (hs.total p)
      dsimp only at h₃
      have h₄ := (le_div_iff₀ (by positivity : 0 < 5 * (Fintype.card V : ℝ))).mp (hp p)
      have h₅ := mul_le_mul_of_nonneg_right h₄ h₀
      change (Fintype.card V : ℝ) * (π p * Z) ≤ _
      linarith only [h₁,h₂,h₃,h₅]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      rfl

/-- The small-side comparison holds for every pivot law with the density bound. -/
theorem small_side (hd : MetricData d) (hs : Sides A B)
    (hw : Overlaps65 w) (hr : Ranked w d) (ha : 128 * mass A ≤ (Fintype.card V : ℝ))
    (π : V → ℝ) (hn : ∀ p, 0 ≤ π p) (ht : ∑ p, π p = 1)
    (hp : ∀ v, π v ≤ 9 / (5 * (Fintype.card V : ℝ))) :
    (42/65) * cost d A B ≤ ∑ p, π p * score d (select65 w p) := by
  have ht' := sides_total hs
  have hN : 0 < (Fintype.card V : ℝ) := by positivity
  have hA : 0 ≤ mass A := Finset.sum_nonneg fun i _ => hs.nnA i
  have hB : 0 < mass B := by linarith
  have hrow (p : V) :
      (Fintype.card V : ℝ) * (42/65) * cost d A B + 6 * mass A * cost d B B -
        (1/3) * (Fintype.card V : ℝ) * miss d A B (select65 w p) ≤
      mass B * score d (select65 w p) := by
    have hR := tiny_row hd hs (select65_bounds hw p) (select65_mass hw p) ha
    have hi := large_internal hd hs (select65_bounds hw p) (select65_mass hw p) ha
    have hBB := mul_le_mul_of_nonneg_right (by linarith : 98 * mass A ≤ mass B)
      (cost_nn hd hs.nnB hs.nnB)
    have hI := mul_le_mul_of_nonneg_left hi hB.le
    linarith only [hR, hBB, hI]
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun p _ => mul_le_mul_of_nonneg_left (hrow p) (hn p))
  have hx (f : V → ℝ) (r : ℝ) : (∑ p, π p * (r * f p)) = r * ∑ p, π p * f p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ht, one_mul, hx] at h
  have hC := cost_nn hd hs.nnA hs.nnB
  have hc := congrArg (fun z => z * cost d A B) ht'
  dsimp only at hc
  apply le_of_mul_le_mul_left _ hB
  linarith only [h, hc, mul_nonneg hA hC, miss_average hd hs hw hr ha π hp]

end OrdinalMaxCut
end

noncomputable section
namespace OrdinalMaxCut
open scoped Classical

variable {V : Type} [Fintype V]

/-! ## A stationary pivot followed by independent rounding -/

/-- One output distribution for a given pivot law. -/
def mixture [DecidableEq V] (w : V → V → Fin 4 → ℝ) (hw : Overlaps65 w)
    (π : V → ℝ) (hn : ∀ i, 0 ≤ π i) (ht : ∑ i, π i = 1) : Lottery V where
  w a := ∑ i, π i * prob (select65 w i) a
  nn a := Finset.sum_nonneg fun i _ => mul_nonneg (hn i)
    (prob_nonneg _ (select65_bounds hw i) a)
  total := by
    have aux (q : V → ℝ) : (∑ a, prob q a) = 1 := by
      convert prob_sum q using 2
      ext a; simp
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, aux, mul_one, ht]

def reward [DecidableEq V] (P : Lottery V) (d : V → V → ℝ) :=
  ∑ a, P.w a * cut d a

theorem mixture_eq [DecidableEq V] (w : V → V → Fin 4 → ℝ) (hw : Overlaps65 w)
    (π : V → ℝ) (hn : ∀ i, 0 ≤ π i) (ht : ∑ i, π i = 1)
    (d : V → V → ℝ) (hd : ∀ i, d i i = 0) :
    reward (mixture w hw π hn ht) d = ∑ i, π i * score d (select65 w i) := by
  have aux (q : V → ℝ) : (∑ a, prob q a * cut d a) = score d q := by
    convert score_eq d hd q using 2
    ext a; simp
  simp only [reward, mixture, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, aux]

theorem stationary_comparison (K : V → V → ℝ) (π : V → ℝ)
    (hn : ∀ p, 0 ≤ π p) (ht : ∑ p, π p = 1)
    (hs : ∀ v, (∑ p, π p * K p v) = π v)
    (P F : V → ℝ) (c : ℝ)
    (hl : ∀ p, 0 ≤ P p - c + (F p - ∑ v, K p v * F v)) :
    c ≤ ∑ p, π p * P p := by
  have htelescope : (∑ p, π p * (∑ v, K p v * F v)) = ∑ p, π p * F p := by
    simp only [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hs]
  have hh := Finset.sum_nonneg (s := Finset.univ) (fun p _ => mul_nonneg (hn p) (hl p))
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, htelescope, ht, one_mul] at hh
  linarith

def side (a : V → Bool) (v : V) : ℝ := if a v then 1 else 0

def other (a : V → Bool) (v : V) : ℝ := if a v then 0 else 1

omit [Fintype V] in
lemma partition (a : V → Bool) : Sides (side a) (other a) := by
  constructor <;> intro i <;> cases hh : a i <;> simp [side, other, hh]

lemma cost_cut (a : V → Bool) (d : V → V → ℝ) :
    cost d (side a) (other a) = cut d a := by
  unfold cost distTo cut
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  cases hi : a i <;> cases hj : a j <;> simp [side, other, hi, hj]

/-- The seven observables, multiplied by n² to match unnormalized cut values. -/
def potential (d : V → V → ℝ) (A B : V → ℝ) (q : Fin 7 → ℝ) (p : V) : ℝ :=
  (Fintype.card V : ℝ) * (q 0 * A p * distTo d A p + q 1 * A p * distTo d B p +
    q 2 * B p * distTo d A p + q 3 * B p * distTo d B p) +
    A p * (q 4 * (cost d A A / 2) + q 5 * (cost d B B / 2) + q 6 * cost d A B)

/-- Local comparison lemma. Each comparator uses one vector common to
all pivot rows. In the exact certificate it is affine on each balance interval.
This proposition is a hypothesis of the upper bound, never an axiom. -/
def Local65 (w : V → V → Fin 4 → ℝ) (d : V → V → ℝ) : Prop :=
  ∀ a : V → Bool, mass (side a) ≤ mass (other a) →
    (Fintype.card V : ℝ) ≤ 128 * mass (side a) →
    ∃ q : Fin 7 → ℝ, ∀ p,
      0 ≤ score d (select65 w p) - 42/65 * cut d a +
        (potential d (side a) (other a) q p -
          ∑ v, kernel65 w p v * potential d (side a) (other a) q v)

variable [Nonempty V]

private theorem ordered_comparison (w : V → V → Fin 4 → ℝ) (hw : Overlaps65 w)
    (π : V → ℝ) (hn : ∀ i, 0 ≤ π i) (ht : ∑ i, π i = 1)
    (hπ : ∀ v, (∑ p, π p * kernel65 w p v) = π v)
    (d : V → V → ℝ) (hd : MetricData d) (hr : Ranked w d)
    (hl : Local65 w d) (a : V → Bool) (ha : mass (side a) ≤ mass (other a)) :
    42/65 * cut d a ≤ ∑ i, π i * score d (select65 w i) := by
  rcases le_total (128 * mass (side a)) (Fintype.card V : ℝ) with hs | hb
  · rw [← cost_cut]
    exact small_side hd (partition a) hw hr hs π hn ht (pivot65_bound hw π hn ht hπ)
  · obtain ⟨q,hq⟩ := hl a ha hb
    exact stationary_comparison (kernel65 w) π hn ht hπ _ (potential d (side a)
      (other a) q) _ hq

abbrev Profile (V : Type) [Fintype V] := V → V ≃ Fin (Fintype.card V)

def pivots (r : Profile V) : V → ℝ :=
  Classical.choose (stationary_exists (kernel65 (slots r)) (kernel65_nn (slots_ok r))
    (kernel65_mass (slots_ok r)))

theorem pivots_spec (r : Profile V) :
    (∀ i, 0 ≤ pivots r i) ∧ (∑ i, pivots r i = 1) ∧
    ∀ v, (∑ p, pivots r p * kernel65 (slots r) p v) = pivots r v :=
  Classical.choose_spec (stationary_exists (kernel65 (slots r)) (kernel65_nn (slots_ok r))
    (kernel65_mass (slots_ok r)))

/-- The same output lottery is used on every metric inducing these rows. -/
def rule65 [DecidableEq V] (r : Profile V) : Lottery V :=
  mixture (slots r) (slots_ok r) (pivots r) (pivots_spec r).1 (pivots_spec r).2.1

theorem rule65_eq [DecidableEq V] (r : Profile V) (d : V → V → ℝ) (hd : ∀ i, d i i = 0) :
    reward (rule65 r) d = ∑ i, pivots r i * score d (select65 (slots r) i) :=
  mixture_eq _ _ _ _ _ d hd

/-- This reduction takes the local inequality as a hypothesis. -/
theorem upper65_of_local [DecidableEq V] (r : Profile V) (d : V → V → ℝ) (hd : MetricData d)
    (hr : ∀ p i j, r p i ≤ r p j → d p j ≤ d p i)
    (hl : Local65 (slots r) d) (a : V → Bool) :
    42/65 * cut d a ≤ reward (rule65 r) d := by
  rw [rule65_eq r d hd.diag]
  obtain ⟨hn,ht,hπ⟩ := pivots_spec r
  have hc := ordered_comparison _ (slots_ok r) (pivots r) hn ht hπ d hd
    (slots_ranked r d hr) hl
  rcases le_total (mass (side a)) (mass (other a)) with ha|ha
  · exact hc a ha
  · let b := fun i => !(a i)
    have hb : side b = other a := by
      funext i
      cases he : a i <;> simp [b, side, other, he]
    have hb' : other b = side a := by
      funext i
      cases he : a i <;> simp [b, side, other, he]
    have h := hc b (by rwa [hb, hb'])
    rw [← cost_cut, hb, hb', cost_flip hd, cost_cut] at h
    exact h

/-- Sharpness for the four-interval lottery. Even choosing arbitrary
rankings in its favor cannot defeat this strict line example. -/
theorem rule65_sharp (D : ℝ) (hD : 0 ≤ D) (hsmall : D < 65/42) :
    ∃ (t : ℕ) (x : Sites t → ℝ) (a : Sites t → Bool), 3 ≤ t ∧ StrictEdges x ∧
      ∀ r : Profile (Sites t), D * reward (rule65 r) (line x) < cut (line x) a := by
  obtain ⟨t,x,a,ht,hx,hp⟩ := star_sharp D hD hsmall
  refine ⟨t,x,a,ht,hx,fun r => hp (rule65 r) ?_⟩
  change reward (rule65 r) (line (right t)) ≤ _
  rw [rule65_eq r _ (by intro i; simp [line])]
  calc
    _ ≤ ∑ p, pivots r p * ((Fintype.card (Sites t) : ℝ) * (42/65)) :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
        (star_score t _ (select65_bounds (slots_ok r) p) (select65_mass (slots_ok r) p))
        ((pivots_spec r).1 p)
    _ = _ := by rw [← Finset.sum_mul, (pivots_spec r).2.1, one_mul]

end OrdinalMaxCut
end

noncomputable section
namespace OrdinalMaxCut
namespace Blocks
abbrev Block := Bool × Fin 4

variable {V : Type} [Fintype V]

def z (a : V → Bool) (w : V → V → Fin 4 → ℝ) (p : V) (i : Block) (v : V) :=
  if a v = i.1 then w p v i.2 else 0

def lift (Z : Block → V → ℝ) (u : Block → ℝ) (v : V) := ∑ i, u i * Z i v

def m (Z : Block → V → ℝ) (i : Block) := mass (Z i)

def matrix (d : V → V → ℝ) (μ : Block → V → ℝ) (i j : Block) := cost d (μ i) (μ j)
def radii (d : V → V → ℝ) (μ : Block → V → ℝ) (p : V) (i : Block) := distTo d (μ i) p

structure Quotient (D : Block → Block → ℝ) (r : Block → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ D i j
  rn : ∀ i, 0 ≤ r i
  sy : ∀ i j, D i j = D j i
  tri : ∀ i j k, D i j ≤ D i k + D k j
  via : ∀ i j, D i j ≤ r i + r j
  radial : ∀ i j, r i ≤ D i j + r j
  ordered : ∀ i j : Block, i.2 < j.2 → r j ≤ r i

def M (b : Block → ℝ) (D : Block → Block → ℝ) (u v : Block → ℝ) :=
  ∑ i, ∑ j, (u i * b i) * (v j * b j) * D i j
def R (b r u : Block → ℝ) := ∑ i, u i * b i * r i
def L (b u : Block → ℝ) := ∑ i, u i * b i
def A (i : Block) : ℝ := if i.1 then 1 else 0
def B (i : Block) : ℝ := if i.1 then 0 else 1
def h (i : Block) : ℝ := h65 i.2
def k (i : Block) : ℝ := k65 i.2
def bar (i : Block) : ℝ := 1 - h i
end Blocks

end OrdinalMaxCut
end

/-! Linear and bilinear identities for the eight blocks. No positivity or
metric hypotheses are needed for these changes of summation order. -/

namespace OrdinalMaxCut.Blocks
open Finset
variable {V : Type} [Fintype V] {Z μ : Block → V → ℝ}

theorem mass_lift (Z : Block → V → ℝ) (u : Block → ℝ) :
    mass (lift Z u) = L (m Z) u := by
  simp only [mass, lift, L, m, mul_sum]
  exact sum_comm

private theorem weighted_lift (hm : ∀ i v, Z i v = m Z i * μ i v)
    (u : Block → ℝ) (f : V → ℝ) :
    (∑ p, lift Z u p * f p) = ∑ i, u i * m Z i * ∑ p, μ i p * f p := by
  simp only [lift, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
  rw [hm]
  ring

theorem radial_lift (d : V → V → ℝ) (hm : ∀ i v, Z i v = m Z i * μ i v)
    (p : V) (u : Block → ℝ) :
    distTo d (lift Z u) p = R (m Z) (radii d μ p) u :=
  weighted_lift hm u (d p)

theorem cost_lift (d : V → V → ℝ) (hm : ∀ i v, Z i v = m Z i * μ i v)
    (u v : Block → ℝ) :
    cost d (lift Z u) (lift Z v) = M (m Z) (matrix d μ) u v := by
  unfold cost M
  rw [weighted_lift hm]
  refine sum_congr rfl fun i _ => ?_
  simp only [radial_lift d hm, R, radii, matrix, cost, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun p _ => ?_
  ring

end OrdinalMaxCut.Blocks

noncomputable section
namespace OrdinalMaxCut.Blocks

variable {V : Type} [Fintype V] {d : V → V → ℝ} {w : V → V → Fin 4 → ℝ}

/-- Compare a constant to a weighted average by checking the support. -/
private lemma le_average {u f : V → ℝ} {c : ℝ} (hu : ∀ x, 0 ≤ u x)
    (hm : mass u = 1) (h : ∀ x, 0 < u x → c ≤ f x) :
    c ≤ ∑ x, u x * f x := by
  calc
    c = ∑ x, u x * c := by rw [← Finset.sum_mul, show ∑ x, u x = 1 from hm, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro x _
      rcases (hu x).eq_or_lt with hx | hx
      · rw [← hx, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (h x hx) hx.le

/-- The pointwise triangle inequality averaged over one endpoint. -/
private lemma avg_triangle (hd : MetricData d) {u : V → ℝ} (hu : ∀ x, 0 ≤ u x)
    (hm : mass u = 1) (p x : V) : distTo d u p ≤ d p x + distTo d u x := by
  calc
    _ ≤ ∑ y, u y * (d p x + d x y) :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hd.tri p y x) (hu y)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        show ∑ y, u y = 1 from hm, one_mul, distTo]

/-- Average over the intermediate block as well. -/
private lemma avg_radial (hd : MetricData d) {u v : V → ℝ}
    (hu : ∀ x, 0 ≤ u x) (hm : mass u = 1) (hv : ∀ x, 0 ≤ v x) (hn : mass v = 1)
    (p : V) : distTo d u p ≤ cost d u v + distTo d v p := by
  rw [cost_flip hd u v, add_comm]
  have h := le_average (f := fun x => d p x + distTo d u x)
    hv hn (fun x _ => avg_triangle hd hu hm p x)
  simpa only [mul_add, Finset.sum_add_distrib, cost, distTo] using h

/-- Independent sampling from each block gives the metric and rank
inequalities, including when both sampled blocks have the same index. -/
private lemma quotient_of_support (hd : MetricData d) (hr : Ranked w d) (p : V)
    (μ : Block → V → ℝ) (hn : ∀ i x, 0 ≤ μ i x) (hm : ∀ i, mass (μ i) = 1)
    (hs : ∀ i x, 0 < μ i x → 0 < w p x i.2) :
    Quotient (matrix d μ) (radii d μ p) where
  nn i j := cost_nn hd (hn i) (hn j)
  rn i := Finset.sum_nonneg fun x _ => mul_nonneg (hn i x) (hd.nn p x)
  sy i j := cost_flip hd (μ i) (μ j)
  tri i j k := by
    calc
      _ ≤ ∑ x, μ i x * (cost d (μ j) (μ k) + distTo d (μ k) x) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (avg_radial hd (hn j) (hm j) (hn k) (hm k) x) (hn i x)
      _ = _ := by
        rw [cost_flip hd (μ j) (μ k)]
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          show ∑ x, μ i x = 1 from hm i, one_mul, matrix, cost]
        rw [add_comm]
  via i j := by
    calc
      _ ≤ ∑ x, μ i x * (d p x + distTo d (μ j) p) := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (by
          rw [hd.sy p x]
          exact avg_triangle hd (hn j) (hm j) x p) (hn i x)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          show ∑ x, μ i x = 1 from hm i, one_mul, radii, distTo]
  radial i j := avg_radial hd (hn i) (hm i) (hn j) (hm j) p
  ordered i j hij := by
    apply le_average (f := d p) (hn i) (hm i)
    intro x hx
    calc
      _ ≤ ∑ y, μ j y * d p x := by
        apply Finset.sum_le_sum
        intro y _
        rcases (hn j y).eq_or_lt with hy | hy
        · rw [← hy, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left
            (hr p x y i.2 j.2 hij (hs i x hx) (hs j y hy)) hy.le
      _ = _ := by rw [← Finset.sum_mul, show ∑ y, μ j y = 1 from hm j, one_mul]

variable [Nonempty V]

/-- Normalize a nonempty block. For an empty block use its full rank
interval, preserving the support condition without changing any mass. -/
private lemma normalize_block (hw : Overlaps65 w) (a : V → Bool) (p : V) (i : Block) :
    ∃ u : V → ℝ, (∀ x, 0 ≤ u x) ∧ mass u = 1 ∧
      (∀ x, 0 < u x → 0 < w p x i.2) ∧
      (∀ x, z a w p i x = m (z a w p) i * u x) := by
  let b := m (z a w p) i
  let r : V → ℝ := fun x => if b = 0 then w p x i.2 else z a w p i x
  have hz (x : V) : 0 ≤ z a w p i x := by
    unfold z
    split
    · exact hw.nn _ _ _
    · exact le_rfl
  have hb (x : V) : z a w p i x ≤ b :=
    Finset.single_le_sum (fun y _ => hz y) (Finset.mem_univ x)
  have hr (x : V) : 0 ≤ r x ∧ r x ≤ w p x i.2 := by
    unfold r
    split
    · exact ⟨hw.nn _ _ _, le_rfl⟩
    · refine ⟨hz x, ?_⟩
      unfold z
      split
      · exact le_rfl
      · exact hw.nn _ _ _
  have hm : 0 < mass r := by
    by_cases he : b = 0
    · simp only [mass, r, he, if_true, hw.col]
      exact mul_pos (by positivity) (tau65_pos _)
    · have hh : 0 ≤ b := Finset.sum_nonneg fun x _ => hz x
      simpa only [r, he, if_false] using (lt_of_le_of_ne hh (Ne.symm he))
  refine ⟨fun x => r x / mass r, fun x => div_nonneg (hr x).1 hm.le, ?_, ?_, ?_⟩
  · change (∑ x, r x / mass r) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hm.ne'
  · intro x hx
    have h : 0 < r x := by simpa only [zero_mul] using (lt_div_iff₀ hm).mp hx
    exact h.trans_le (hr x).2
  · intro x
    change z a w p i x = b * (r x / mass r)
    by_cases he : b = 0
    · rw [he, zero_mul]
      exact le_antisymm ((hb x).trans_eq he) (hz x)
    · have hh : r = z a w p i := by simp [r, he]
      have hrb : mass r = b := by rw [hh]; rfl
      rw [hrb, hh, mul_div_cancel₀ _ he]

theorem quotient_exists (hd : MetricData d) (hw : Overlaps65 w) (hr : Ranked w d)
    (a : V → Bool) (p : V) :
    ∃ μ : Block → V → ℝ, (∀ i v, z a w p i v = m (z a w p) i * μ i v) ∧
      Quotient (matrix d μ) (radii d μ p) := by
  obtain ⟨μ, hμ⟩ := Classical.axiomOfChoice (normalize_block hw a p)
  exact ⟨μ, fun i => (hμ i).2.2.2,
    quotient_of_support hd hr p μ (fun i => (hμ i).1) (fun i => (hμ i).2.1)
      (fun i => (hμ i).2.2.1)⟩

end OrdinalMaxCut.Blocks
end

/-!
# Lifting the eight block coefficients to the vertices

The side of a vertex fixes the Boolean coordinate. Its rank slot can still
contribute to more than one interval, with exactly the original weights.
-/

noncomputable section
namespace OrdinalMaxCut.Blocks

variable {V : Type} [Fintype V] {w : V → V → Fin 4 → ℝ}

omit [Fintype V] in
private lemma lift_slot (a : V → Bool) (p : V) (u : Block → ℝ) (v : V) :
    lift (z a w p) u v = ∑ s, w p v s * u (a v, s) := by
  cases he : a v <;>
    simp [lift, z, Fintype.sum_prod_type, Fintype.sum_bool, he, mul_comm]

theorem lift_A (hw : Overlaps65 w) (a : V → Bool) (p : V) :
    lift (z a w p) A = side a := by
  funext v
  rw [lift_slot]
  change (∑ s, w p v s * side a v) = side a v
  rw [← Finset.sum_mul, hw.row, one_mul]

theorem lift_B (hw : Overlaps65 w) (a : V → Bool) (p : V) :
    lift (z a w p) B = other a := by
  funext v
  rw [lift_slot]
  change (∑ s, w p v s * other a v) = other a v
  rw [← Finset.sum_mul, hw.row, one_mul]

theorem lift_h (_hw : Overlaps65 w) (a : V → Bool) (p : V) :
    lift (z a w p) h = select65 w p := by
  funext v
  exact lift_slot a p h v

theorem lift_bar (hw : Overlaps65 w) (a : V → Bool) (p : V) :
    lift (z a w p) bar = fun i => 1 - select65 w p i := by
  funext v
  rw [lift_slot]
  simp only [bar, h, mul_sub, mul_one, Finset.sum_sub_distrib, hw.row, select65]

theorem lift_kA [Nonempty V] (_hw : Overlaps65 w) (a : V → Bool) (p : V) :
    lift (z a w p) (fun i => k i * A i) =
      fun v => (Fintype.card V : ℝ) * kernel65 w p v * side a v := by
  funext v
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [lift_slot, kernel65, mul_comm (Fintype.card V : ℝ), div_mul_cancel₀ _ hn]
  simp only [k, A, side, mul_assoc, Finset.sum_mul]

theorem lift_kB [Nonempty V] (_hw : Overlaps65 w) (a : V → Bool) (p : V) :
    lift (z a w p) (fun i => k i * B i) =
      fun v => (Fintype.card V : ℝ) * kernel65 w p v * other a v := by
  funext v
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  rw [lift_slot, kernel65, mul_comm (Fintype.card V : ℝ), div_mul_cancel₀ _ hn]
  simp only [k, B, other, mul_assoc, Finset.sum_mul]

theorem m_nonneg (hw : Overlaps65 w) (a : V → Bool) (p : V) :
    ∀ i, 0 ≤ m (z a w p) i := by
  intro i
  unfold m mass z
  refine Finset.sum_nonneg fun v _ => ?_
  split
  · exact hw.nn p v _
  · exact le_rfl

theorem m_stratum (hw : Overlaps65 w) (a : V → Bool) (p : V) :
    ∀ s, m (z a w p) (true,s) + m (z a w p) (false,s) =
      (Fintype.card V : ℝ) * tau65 s := by
  intro s
  unfold m mass
  rw [← Finset.sum_add_distrib, ← hw.col p s]
  exact Finset.sum_congr rfl fun v _ => by cases he : a v <;> simp [z, he]

end OrdinalMaxCut.Blocks
end

noncomputable section
namespace OrdinalMaxCut.Blocks

def kA (i : Block) := k i * A i
def kB (i : Block) := k i * B i

/-- Homogeneous version of the local comparison. The paper uses n = 1
and total block mass one. In the finite graph proof n counts rank slots. -/
def comparison (n : ℝ) (q : Fin 7 → ℝ) (e : ℝ)
    (b : Block → ℝ) (D : Block → Block → ℝ) (r : Block → ℝ) :=
  M b D h bar - 42/65 * M b D A B +
  (n * (q 0 * e * R b r A + q 1 * e * R b r B +
    q 2 * (1-e) * R b r A + q 3 * (1-e) * R b r B) -
    (q 0 * M b D kA A + q 1 * M b D kA B + q 2 * M b D kB A + q 3 * M b D kB B) +
    (e - L b kA / n) * (q 4 * (M b D A A / 2) + q 5 * (M b D B B / 2) + q 6 * M b D A B))

/-- The proposition proved in VerifiedMaxCut.lean. It involves only eight blocks,
their pair distances, and their radii. No vertex type, rankings, pivot law,
random rounding or asymptotics occur in this statement. -/
def Certificate65 : Prop :=
  ∀ α : ℝ, 1/128 ≤ α → α ≤ 1/2 →
    ∃ q : Fin 7 → ℝ, ∀ (e : ℝ) (b : Block → ℝ) (D : Block → Block → ℝ) (r : Block → ℝ),
      (e = 0 ∨ e = 1) → (∀ i, 0 ≤ b i) →
      (∀ s, b (true,s) + b (false,s) = tau65 s) →
      L b A = α → Blocks.Quotient D r → 0 ≤ comparison 1 q e b D r

private lemma L_scale (n : ℝ) (b u : Block → ℝ) :
    L (fun i => b i / n) u = L b u / n := by
  unfold L
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma R_scale (n : ℝ) (b r u : Block → ℝ) :
    R (fun i => b i / n) r u = R b r u / n := by
  unfold R
  simp only [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma M_scale (n : ℝ) (b : Block → ℝ) (D : Block → Block → ℝ)
    (u v : Block → ℝ) :
    M (fun i => b i / n) D u v = M b D u v / n^2 := by
  simp only [M, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma scaled (hc : Certificate65) (n a : ℝ) (hn : 0 < n)
    (ha : n ≤ 128 * a) (hb : 2 * a ≤ n) :
    ∃ q : Fin 7 → ℝ, ∀ (e : ℝ) (b : Block → ℝ) (D : Block → Block → ℝ) (r : Block → ℝ),
      (e = 0 ∨ e = 1) → (∀ i, 0 ≤ b i) →
      (∀ s, b (true,s) + b (false,s) = n * tau65 s) →
      L b A = a → Blocks.Quotient D r → 0 ≤ comparison n q e b D r := by
  obtain ⟨q,hq⟩ := hc (a/n) ((le_div_iff₀ hn).mpr (by linarith))
    ((div_le_iff₀ hn).mpr (by linarith))
  refine ⟨q,fun e b D r he hnn hw ht hd => ?_⟩
  have hw' (s : Fin 4) : b (true,s) / n + b (false,s) / n = tau65 s := by
    rw [← add_div, hw, mul_div_cancel_left₀ _ hn.ne']
  have hq' := hq e (fun i => b i / n) D r he
    (fun i => div_nonneg (hnn i) hn.le) hw' (by rw [L_scale, ht]) hd
  have hid : comparison 1 q e (fun i => b i / n) D r = comparison n q e b D r / n^2 := by
    simp only [comparison, M_scale, R_scale, L_scale, div_one]
    field_simp
    ring
  rw [hid] at hq'
  simpa only [zero_mul] using (le_div_iff₀ (sq_pos_of_pos hn)).mp hq'

variable {V : Type} [Fintype V] [Nonempty V]

private lemma potential_sum (d : V → V → ℝ) (X Y K : V → ℝ) (q : Fin 7 → ℝ) :
    let n := (Fintype.card V : ℝ)
    let U := fun v => n * K v * X v
    let W := fun v => n * K v * Y v
    (∑ v, K v * potential d X Y q v) =
      (q 0 * cost d U X + q 1 * cost d U Y + q 2 * cost d W X + q 3 * cost d W Y) +
        mass U / n * (q 4 * (cost d X X / 2) + q 5 * (cost d Y Y / 2) + q 6 * cost d X Y) := by
  intro n U W
  have hu : mass U / n = ∑ v, K v * X v := by
    have hn : n ≠ 0 := by unfold n; positivity
    unfold mass U
    simp only [mul_assoc, ← Finset.mul_sum, mul_div_cancel_left₀ _ hn]
  rw [hu, Finset.sum_mul]
  unfold potential
  generalize q 4 * (cost d X X / 2) + q 5 * (cost d Y Y / 2) + q 6 * cost d X Y = c
  conv_rhs => simp only [cost, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold U W n
  ring

omit [Nonempty V] in
private lemma score_cost (d : V → V → ℝ) (q : V → ℝ) :
    cost d q (fun v => 1 - q v) = score d q := by
  simp only [cost, distTo, score, Finset.mul_sum, mul_assoc]

/-- Lift a normalized eight-block comparison to the actual finite metric.
The comparator is fixed before the vector q, which is fixed before the pivot. -/
theorem local_of_certificate (hc : Certificate65) {d : V → V → ℝ}
    {w : V → V → Fin 4 → ℝ} (hd : MetricData d) (hw : Overlaps65 w)
    (hr : Ranked w d) : Local65 w d := by
  intro a ha hb
  obtain ⟨q,hq⟩ := scaled hc _ _ (by positivity) hb
    (by linarith [sides_total (partition a)])
  refine ⟨q,fun p => ?_⟩
  obtain ⟨μ, hm, hD⟩ := quotient_exists hd hw hr a p
  have he : side a p = 0 ∨ side a p = 1 := by cases hi : a p <;> simp [side, hi]
  have hwA : L (m (z a w p)) A = mass (side a) := by
    rw [← mass_lift, lift_A hw]
  have hp := hq (side a p) _ _ _ he (m_nonneg hw a p) (m_stratum hw a p) hwA hD
  have ho : 1 - side a p = other a p := by linarith [(partition a).total p]
  have hkA : lift (z a w p) kA =
      fun v => (Fintype.card V : ℝ) * kernel65 w p v * side a v := lift_kA hw a p
  have hkB : lift (z a w p) kB =
      fun v => (Fintype.card V : ℝ) * kernel65 w p v * other a v := lift_kB hw a p
  simp only [comparison, ← cost_lift d hm, ← radial_lift d hm, ← mass_lift,
    hkA, hkB, lift_A hw, lift_B hw, lift_h hw, lift_bar hw,
    score_cost, ho] at hp
  rw [potential_sum, ← cost_cut]
  unfold potential
  linarith only [hp]

/-- The conditional upper theorem, with only a fixed-dimensional
rational certificate as hypothesis. -/
theorem upper65 (hc : Certificate65) [DecidableEq V] (r : Profile V)
    (d : V → V → ℝ) (hd : MetricData d)
    (hr : ∀ p i j, r p i ≤ r p j → d p j ≤ d p i) (a : V → Bool) :
    42/65 * cut d a ≤ reward (rule65 r) d :=
  upper65_of_local r d hd hr
    (local_of_certificate hc hd (slots_ok r) (slots_ranked r d hr)) a

end OrdinalMaxCut.Blocks
end

/-! ## Requiring a proper cut

Use a singleton if the random assignment is constant. This modification
is ordinal and cannot decrease the cut weight on a nonnegative metric.
-/

noncomputable section
namespace OrdinalMaxCut
variable {V : Type} [Fintype V] [DecidableEq V]

def Proper (a : V → Bool) := ∃ i j, a i = true ∧ a j = false

open scoped Classical in
def repair (v : V) (a : V → Bool) : V → Bool :=
  if Proper a then a else fun i => decide (i = v)

omit [Fintype V] in
theorem repair_proper (v : V) (hv : ∃ u, u ≠ v) (a : V → Bool) : Proper (repair v a) := by
  unfold repair
  split
  · assumption
  · obtain ⟨u, hu⟩ := hv
    exact ⟨v, u, by simp [hu]⟩

theorem repair_gain (v : V) (a : V → Bool) (d : V → V → ℝ) (hd : MetricData d) :
    cut d a ≤ cut d (repair v a) := by
  unfold repair
  split
  · exact le_rfl
  · rename_i h
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [if_neg (show ¬(a i = true ∧ a j = false) from fun hij => h ⟨i,j,hij⟩)]
    split
    · exact hd.nn i j
    · exact le_rfl

/-- Guarantee for the algorithm including the final feasibility step. -/
theorem proper_upper65 [Nonempty V] (hc : Blocks.Certificate65) (r : Profile V)
    (d : V → V → ℝ) (hd : MetricData d)
    (hr : ∀ p i j, r p i ≤ r p j → d p j ≤ d p i) (v : V) (hv : ∃ u, u ≠ v) :
    (∀ a, Proper (repair v a)) ∧ ∀ b,
      42/65 * cut d b ≤ ∑ a, (rule65 r).w a * cut d (repair v a) := by
  refine ⟨repair_proper v hv,fun b => (Blocks.upper65 hc r d hd hr b).trans ?_⟩
  exact Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (repair_gain v a d hd) ((rule65 r).nn a)

/- A slot contained entirely in one rank interval receives exactly its bias. -/
omit [DecidableEq V] in
private lemma deterministic_slot (r : Profile V) (p v : V) (s : Fin 4)
    (hh : slots r p v s = 1) : select65 (slots r) p v = h65 s := by
  have hx : ∀ j, j ≠ s → slots r p v j = 0 := by
    intro j hj
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({s,j} : Finset (Fin 4)))
      (f := slots r p v) (fun i _ _ => (slots_ok r).nn p v i)
    rw [Finset.sum_pair hj.symm, hh, (slots_ok r).row] at hle
    linarith [(slots_ok r).nn p v j]
  unfold select65
  rw [Finset.sum_eq_single s, hh, one_mul]
  · intro j _ hj
    rw [hx j hj, zero_mul]
  · simp

omit [DecidableEq V] in
private lemma extreme_slots (r : Profile V) (p : V) (hn : 7 ≤ Fintype.card V) :
    ∃ i j, select65 (slots r) p i = 1 ∧ select65 (slots r) p j = 0 := by
  let n := Fintype.card V
  have hnr : (7 : ℝ) ≤ n := by exact_mod_cast hn
  let i := (r p).symm ⟨0, by omega⟩
  let j := (r p).symm ⟨n-1, by unfold n; omega⟩
  have h0 : edge65 n 0 = 0 := edge65_zero n
  have h1 : 1 ≤ edge65 n 1 := by
    have h := edge65_step n 0
    norm_num [tau65, edge65_zero] at h
    linarith
  have h4 : edge65 n 4 = n := edge65_end n
  have h3 : edge65 n 3 ≤ ((n-1 : ℕ) : ℝ) := by
    have h := edge65_step n 3
    norm_num [tau65, Fin.coe_ofNat_eq_mod, edge65_end] at h
    rw [Nat.cast_sub (by unfold n; omega : 1 ≤ n), Nat.cast_one]
    linarith
  refine ⟨i,j,?_,?_⟩
  · rw [deterministic_slot r p i 0]
    · norm_num [h65, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    simp only [slots, i, Equiv.apply_symm_apply]
    change prefix65 0 (edge65 n 1) - prefix65 0 (edge65 n 0) = 1
    rw [prefix65_full (by simpa using h1), prefix65_zero (by simp [h0]), sub_zero]
  · rw [deterministic_slot r p j 3]
    · norm_num [h65, Fin.ext_iff, Fin.coe_ofNat_eq_mod]
    simp only [slots, j, Equiv.apply_symm_apply]
    change prefix65 (n-1) (edge65 n 4) - prefix65 (n-1) (edge65 n 3) = 1
    rw [prefix65_full (by rw [h4, Nat.sub_add_cancel (by unfold n; omega : 1 ≤ n)]),
      prefix65_zero h3, sub_zero]

/-- Above six vertices the extreme slots already force a proper cut. -/
theorem zero_improper [Nonempty V] (r : Profile V) (hn : 7 ≤ Fintype.card V)
    (a : V → Bool) (ha : ¬ Proper a) : (rule65 r).w a = 0 := by
  unfold rule65 mixture
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨i,j,hi,hj⟩ := extreme_slots r p hn
  apply mul_eq_zero_of_right
  unfold prob
  cases hai : a i with
  | false =>
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coin, hai, hi])
  | true =>
    have haj : a j = true := by
      cases h : a j
      · exact False.elim (ha ⟨i,j,hai,h⟩)
      · rfl
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [coin, haj, hj])

theorem proper_sharp (D : ℝ) (hD : 0 ≤ D) (hsmall : D < 65/42) :
    ∃ (t : ℕ) (x : Sites t → ℝ) (a : Sites t → Bool), 3 ≤ t ∧ StrictEdges x ∧
      ∀ (r : Profile (Sites t)) (v : Sites t),
        D * (∑ b, (rule65 r).w b * cut (line x) (repair v b)) < cut (line x) a := by
  obtain ⟨t,x,a,ht,hx,h⟩ := rule65_sharp D hD hsmall
  refine ⟨t,x,a,ht,hx,fun r v => ?_⟩
  have hcard : 7 ≤ Fintype.card (Sites t) := by rw [sites_card]; omega
  have heq : (∑ b, (rule65 r).w b * cut (line x) (repair v b)) =
      reward (rule65 r) (line x) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : Proper b
    · simp [repair, hb]
    · simp [zero_improper r hcard b hb]
  rw [heq]
  exact h r

end OrdinalMaxCut
end

#print axioms OrdinalMaxCut.maxcut_lower
#print axioms OrdinalMaxCut.rule65_sharp
#print axioms OrdinalMaxCut.small_side
#print axioms OrdinalMaxCut.Blocks.upper65
#print axioms OrdinalMaxCut.proper_upper65
#print axioms OrdinalMaxCut.proper_sharp
