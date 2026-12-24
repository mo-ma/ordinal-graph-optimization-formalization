import OrdinalMST.General.Windows.Cutoff
import OrdinalMST.General.Windows.Middle

/-!
# Combining the three row ranges for deferred shortening

The main theorem in this file, `area_from_rows`, takes finite row data
for the two cutoffs. It proves the normalized one-arm estimate, including
the choices of cutoff and all quadratic comparisons.

The row data keep the remaining geometric obligations explicit. In
particular the hypotheses comparing horizontal with vertical sums must
be justified using compatible partitions of the same planar sets. An
arbitrary choice of sample points would not be sufficient.
-/

noncomputable section
namespace OrdinalMST.Balance

variable {z U M M' area : ℝ}

theorem Mesh.nonneg {a b : ℝ} (q : Mesh a b) {f : ℝ → ℝ}
    (h : ∀ x, a < x → x < b → 0 ≤ f x) : 0 ≤ q.eval f := by
  have hh := q.mono (f := fun x => 0*x + 0) (g := f)
    (fun x hl hr => by simpa using h x hl hr)
  rw [q.affine] at hh
  simpa using hh

/-- Three pieces of the positive axis, with g and D the untrimmed
vertical and empty-window lengths respectively. -/
structure Positive (z U : ℝ) where
  l : Mesh 0 (1-z)
  m : Mesh (1-z) (1/2)
  r : Mesh (1/2) 1
  cut : r.Cut z
  g : ℝ → ℝ
  D : ℝ → ℝ
  nonneg : ∀ x, 0 < x → x < 1/2 → 0 ≤ D x
  envelope : ∀ x, 0 < x → x < 1/2 → 1-x ≤ g x + 2*D x
  firstSite : ∀ x, 0 < x → x < 1-z → 1-2*x-U ≤ 2*D x
  above : ∀ x, 1/2 < x → x < 1 → D x = 0
  vertical : ∀ x, 1/2 < x → x < 1 → x ≤ g x

namespace Positive

variable (p : Positive z U)

def excess : ℝ :=
  let E := fun x => rowExcess z (p.g x) (1-x) (p.D x)
  p.l.eval E + p.m.eval E + p.r.eval E

def W : ℝ :=
  let f := fun x => rowSurplus z (p.g x) x
  p.m.eval f + p.r.eval f

def L : ℝ := p.l.eval (fun x => rowLoss z (p.g x) U x)

theorem lower : 1/4 + p.W - p.L ≤ p.excess :=
  positive_sum p.l p.m p.r p.cut p.g p.D p.nonneg p.envelope p.firstSite p.above p.vertical

theorem simple (hu : U ≤ 2*z-1) : 1/4 ≤ p.excess := by
  have hw : 0 ≤ p.W :=
    add_nonneg (p.m.nonneg (fun _ _ _ => le_max_right _ _))
      (p.r.nonneg (fun _ _ _ => le_max_right _ _))
  have hl : p.L ≤ 0 := by
    have hh := p.l.mono (f := fun x => rowLoss z (p.g x) U x) (g := fun x => 0*x+0)
      (fun x _ hx => by simp [no_row_loss hx.le hu])
    rw [p.l.affine] at hh
    simpa [L] using hh
  linarith only [p.lower, hw, hl]

end Positive

/-- The front range and the second surplus W₂. M may already be
capped at 3z−1. E denotes the excess on a negative row. -/
structure Front (z M : ℝ) where
  q : Mesh 0 (2*z-1)
  cut₁ : q.Cut (2*(M-1/2)/3)
  cut₂ : q.Cut (M-z)
  P : ℝ → ℝ
  Q : ℝ → ℝ
  E : ℝ → ℝ
  vertical : ∀ t, 0 < t → t < 2*z-1 → min z (M-t) ≤ P t
  basic : ∀ t, 0 < t → t < 2*z-1 → max (P t-Q t) 0 ≤ E t

namespace Front

variable (f : Front z M)

def W₂ : ℝ := f.q.eval (fun t => max (f.P t - max (M-t) ((1+t)/2)) 0)

def excess : ℝ := f.q.eval f.E

def crossing : ℝ := f.q.eval (fun t => max (f.Q t - (1+t)/2) 0)

theorem lower (hM : M ≤ 3*z-1) :
    B z (M-(2*z-1)) + f.W₂ ≤ f.excess + f.crossing :=
  front_sum_split f.q hM f.cut₁ f.cut₂ f.P f.Q f.E f.vertical f.basic

end Front

/-- A partition for which the positive loss also has a horizontal
description. Its mesh is in the coordinate v = U − t. -/
structure Negative (z U M area : ℝ) (p : Positive z U) where
  f : Front z (min M (3*z-1))
  q : Mesh 0 (U-(2*z-1))
  cut : q.Cut (U-z)
  h : ℝ → ℝ
  lossExchange : p.L = q.eval (fun v => lost z (U-v) (h (U-v)))
  frontExchange : f.crossing ≤ p.W
  budget : p.excess + f.excess ≤ 2*area

/-- Data for one cutoff before using the site connecting the two cutoffs.
The budgets follow from equality of total horizontal and vertical area
and nonnegative excess on the omitted negative rows. -/
structure Profile (z U M area : ℝ) where
  p : Positive z U
  budget : p.excess ≤ 2*area
  boundary : U ≤ M
  neg : 2*z-1 < U → Negative z U M area p

/-- Middle and back rows needed in the second pass only. The back functions
may be extended by zero beyond the left endpoint. The integral of their
surplus is charged against W₂. -/
structure Further {p : Positive z U} (n : Negative z U M area p) where
  N : ℝ
  cuts : MiddleCuts n.q (M-U) (U+z-N)
  g : ℝ → ℝ
  D : ℝ → ℝ
  middle : ∀ t, 2*z-1 < t → t < U → MiddleRow z U M N t (g t) (n.h t) (D t)
  q : Mesh 0 (3*z-1-M)
  backCuts : BackCuts q (M-U) (U+z-N)
  P : ℝ → ℝ
  Q : ℝ → ℝ
  E : ℝ → ℝ
  vertical : ∀ u, M < u → u < 3*z-1 → min z (N-u) ≤ P u
  basic : ∀ u, M < u → u < 3*z-1 → max (P u-Q u) 0 ≤ E u
  backExchange : q.eval (fun w => max (Q (M+w)-(1+(M+w))/3) 0) ≤ n.f.W₂
  budget :
    p.excess + n.f.excess +
      n.q.eval (fun v => rowExcess z (g (U-v)) (n.h (U-v)) (D (U-v))) +
      q.eval (fun w => E (M+w)) ≤ 2*area

/-- If the front alone suffices, the remaining rows can be ignored. -/
private theorem enough_front {p : Positive z U} (n : Negative z U M area p)
    (hu : U ≤ 1)
    (hb : loss z (U-(2*z-1)) ≤ B z (min M (3*z-1)-(2*z-1))) :
    1/8 ≤ area := by
  have hz : z ≤ 1 := by linarith only [p.l.ordered]
  have hl : p.L ≤ loss z (U-(2*z-1)) :=
    n.lossExchange.trans_le (loss_sum_le n.q hz hu n.cut n.h)
  have hw : 0 ≤ n.f.W₂ := n.f.q.nonneg (fun _ _ _ => le_max_right _ _)
  have hf := n.f.lower (min_le_right _ _)
  linarith only [p.lower, n.budget, n.frontExchange, hb, hl, hw, hf]

/-- Both cutoffs saturate at M = 3z−1. -/
private theorem saturated {p : Positive z U} (n : Negative z U M area p)
    (hu : U ≤ 1) (he : 1/2 ≤ z^2) (hM : 3*z-1 ≤ M) : 1/8 ≤ area := by
  have hz : 1/2 ≤ z := by linarith only [p.m.ordered]
  apply enough_front n hu
  rw [min_eq_right hM, show 3*z-1-(2*z-1) = z by ring]
  have hb : B z z = (2*z-1)^2/4 := by
    unfold B
    rw [max_eq_left (show 0 ≤ z-(3/2-2*z) by linarith),
      max_eq_left (show 0 ≤ z-(1-z) by linarith)]
    ring
  rw [hb]
  exact full_front he n.q.ordered

/-- If the first cutoff fails to supply the area, the boundary M' is
small enough for the geometric connecting-site argument. -/
theorem first_pass (s : Profile (713/1000) U M' area) (hu : U ≤ 1) :
    1/8 ≤ area ∨ M' < (1+U)/2 := by
  rcases le_or_gt U (2*(713/1000)-1) with h | h
  · exact Or.inl (by linarith only [s.p.simple h, s.budget])
  rcases lt_or_ge M' ((1+U)/2) with hb | hb
  · exact Or.inr hb
  left
  rcases le_total (3*(713/1000)-1) M' with hm | hm
  · exact saturated (s.neg h) hu (by norm_num) hm
  · apply enough_front (s.neg h) hu
    rw [min_eq_left hm]
    exact first_cutoff_M h.le hm hb

/-- Recombine the three negative ranges. W, W₂ and the actual loss
cancel, leaving exactly the inequality proved by Balance.balance. -/
theorem three_ranges {p : Positive z U} {n : Negative z U M area p}
    (r : Further n) (he : z^2 = 1/2) (hu : U ≤ 1) (hum : U ≤ M) :
    1/8 ≤ area := by
  have hz : 1/2 ≤ z := by linarith only [p.m.ordered]
  have hz' : z ≤ 1 := by linarith only [p.l.ordered]
  have ht := n.q.ordered
  have hM : M ≤ 3*z-1 := by linarith only [r.q.ordered]
  have hfront := n.f.lower (min_le_right _ _)
  rw (occs := .pos [1]) [min_eq_left hM] at hfront
  have hmiddle := middle_total n.q hz' (by linarith) hu hum n.cut r.cuts
    r.g n.h r.D r.middle
  rw [← n.lossExchange] at hmiddle
  have hback := back_total r.q r.backCuts r.P r.Q r.E r.vertical r.basic
  have hbal := balance (z := z) (X := M-(2*z-1)) (T := U-(2*z-1)) (δ := U+z-r.N)
    (by linarith) he (by linarith) ht (by linarith) (by linarith)
  rw [show M-(2*z-1)-(U-(2*z-1)) = M-U by ring,
      show z-(M-(2*z-1)) = 3*z-1-M by ring] at hbal
  linarith only [hbal, hfront, hmiddle, hback, p.lower, n.frontExchange,
    r.backExchange, r.budget]

/-- Normalized one-arm area from finite row estimates. Further rows
are needed only after all three easy cases have been excluded. -/
theorem area_from_rows (s₀ : Profile (713/1000) U M' area) (hu : U ≤ 1)
    (he : z^2 = 1/2) (s : Profile z U M area)
    (bridge : M' < (1+U)/2 → ∀ h : 2*z-1 < U,
      M < 3*z-1 → Nonempty (Further (s.neg h))) : 1/8 ≤ area := by
  rcases first_pass s₀ hu with h | h
  · exact h
  rcases le_or_gt U (2*z-1) with ht | ht
  · linarith only [s.p.simple ht, s.budget]
  rcases le_or_gt (3*z-1) M with hm | hm
  · exact saturated (s.neg ht) hu he.ge hm
  obtain ⟨f⟩ := bridge h ht hm
  exact three_ranges f he hu s.boundary

end OrdinalMST.Balance
end
