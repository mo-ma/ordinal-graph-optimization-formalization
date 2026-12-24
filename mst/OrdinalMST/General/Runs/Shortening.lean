import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Interval geometry for a comparison chain

All occurrences keep coordinates, even after being removed from the retained list.
An operation records only its two ends and its size. The theorems apply to any
sequence of violations, so in particular they apply to both cutoff rules.
-/

noncomputable section

namespace OrdinalMST.Shortening

variable {I V : Type*} [LinearOrder I] [PseudoMetricSpace V]

structure State (I : Type*) where
  left : I → ℝ
  right : I → ℝ
  kept : I → Prop

structure Cut (I : Type*) where
  a : I
  b : I
  δ : ℝ

def State.gap (s : State I) (i j : I) : ℝ := s.left j - s.right i
def State.width (s : State I) (i : I) : ℝ := s.right i - s.left i
def State.span (s : State I) (i j : I) : ℝ := s.right j - s.left i

structure Good (site : I → V) (s : State I) : Prop where
  outer : ∀ ⦃i j⦄, i ≤ j → dist (site i) (site j) ≤ s.span i j
  left_mono : ∀ ⦃i j⦄, s.kept i → s.kept j → i ≤ j → s.left i ≤ s.left j
  right_mono : ∀ ⦃i j⦄, s.kept i → s.kept j → i ≤ j → s.right i ≤ s.right j

structure Valid (site : I → V) (s : State I) (c : Cut I) : Prop where
  first : s.kept c.a
  last : s.kept c.b
  lt : c.a < c.b
  pos : 0 < c.δ
  size : c.δ = s.gap c.a c.b - dist (site c.a) (site c.b)

def State.shorten (s : State I) (c : Cut I) : State I where
  left i := if c.a < i then s.left i - c.δ else s.left i
  right i := if c.b ≤ i then s.right i - c.δ else s.right i
  kept i := s.kept i ∧ (c.a < i → i < c.b →
    s.left c.a ≤ s.left i - c.δ ∧ s.right i ≤ s.right c.b - c.δ)

variable {site : I → V} {s : State I} {c : Cut I} {i j : I}

theorem Good.ordered (hs : Good site s) (i : I) : s.left i ≤ s.right i := by
  have h := hs.outer (le_refl i)
  simpa [State.span, sub_nonneg] using h

theorem Valid.closed (h : Valid site s c) :
    (s.shorten c).gap c.a c.b = dist (site c.a) (site c.b) := by
  have hδ := h.size
  simp only [State.gap, State.shorten, if_pos h.lt, if_neg (not_le.mpr h.lt)] at hδ ⊢
  linarith only [hδ]

theorem Valid.gap_mono (h : Valid site s c) (hij : i < j) :
    (s.shorten c).gap i j ≤ s.gap i j := by
  simp only [State.gap, State.shorten]
  by_cases hi : c.b ≤ i
  · have hj := lt_trans h.lt (lt_of_le_of_lt hi hij)
    simp only [if_pos hi, if_pos hj]
    linarith
  · rw [if_neg hi]
    split
    · linarith only [h.pos]
    · exact le_rfl

def Cut.contribution (i : I) (c : Cut I) : ℝ := if c.a < i ∧ i < c.b then c.δ else 0

theorem Valid.width_eq (h : Valid site s c) (i : I) :
    (s.shorten c).width i = s.width i + Cut.contribution i c := by
  simp only [State.width, State.shorten, Cut.contribution]
  rcases lt_or_ge i c.b with hi | hi
  · simp only [if_neg (not_le.mpr hi), hi, and_true]
    split <;> linarith
  · have ha := lt_of_lt_of_le h.lt hi
    simp only [if_pos hi, if_pos ha, not_lt.mpr hi, and_false, if_false]
    linarith

/-- Only spans enclosing the entire shortcut can decrease. The two old
outer bounds and the metric triangle inequality pay for this decrease. -/
theorem Valid.outer (h : Valid site s c) (hs : Good site s) (hij : i ≤ j) :
    dist (site i) (site j) ≤ (s.shorten c).span i j := by
  have ho := hs.outer hij
  simp only [State.span, State.shorten] at ho ⊢
  by_cases hi : c.a < i
  · rw [if_pos hi]
    split <;> linarith only [ho, h.pos]
  · rw [if_neg hi]
    split
    next hj =>
      have hl := hs.outer (not_lt.mp hi)
      have hr := hs.outer hj
      have hδ := h.size
      simp only [State.span, State.gap] at hl hr hδ
      linarith only [hl, hr, hδ, dist_triangle (site i) (site c.a) (site j),
        dist_triangle (site c.a) (site c.b) (site j)]
    next => exact ho

theorem Valid.good (h : Valid site s c) (hs : Good site s) : Good site (s.shorten c) := by
  have hk : s.right c.a ≤ s.left c.b - c.δ := by
    have hδ := h.size
    unfold State.gap at hδ
    linarith only [hδ, dist_nonneg (x := site c.a) (y := site c.b)]
  refine ⟨fun _ _ hij => h.outer hs hij, ?_, ?_⟩
  · intro i j hi hj hij
    have old := hs.left_mono hi.1 hj.1 hij
    simp only [State.shorten]
    by_cases ha : c.a < i
    · rw [if_pos ha, if_pos (lt_of_lt_of_le ha hij)]
      exact sub_le_sub_right old _
    · rw [if_neg ha]
      split
      next hja =>
        apply (hs.left_mono hi.1 h.first (not_lt.mp ha)).trans
        rcases lt_or_ge j c.b with hjb | hjb
        · exact (hj.2 hja hjb).1
        · exact (hs.ordered c.a).trans (hk.trans
            (sub_le_sub_right (hs.left_mono h.last hj.1 hjb) _))
      next => exact old
  · intro i j hi hj hij
    have old := hs.right_mono hi.1 hj.1 hij
    simp only [State.shorten]
    by_cases hb : c.b ≤ i
    · rw [if_pos hb, if_pos (hb.trans hij)]
      exact sub_le_sub_right old _
    · rw [if_neg hb]
      split
      next hjb =>
        refine le_trans ?_ (sub_le_sub_right (hs.right_mono h.last hj.1 hjb) c.δ)
        rcases lt_or_ge c.a i with hai | hai
        · exact (hi.2 hai (not_le.mp hb)).2
        · exact (hs.right_mono hi.1 h.first hai).trans (hk.trans
            (sub_le_sub_right (hs.ordered c.b) _))
      next => exact old

/-- Removing a site does not remove the obstruction to any window containing
its interval. One of the retained endpoints also lies in that window. -/
theorem Valid.removed (h : Valid site s c) (hs : Good site s)
    (hi : s.kept i) (hr : ¬ (s.shorten c).kept i) :
    ∃ j, (s.shorten c).kept j ∧ (s.shorten c).left i ≤ (s.shorten c).left j ∧
      (s.shorten c).right j ≤ (s.shorten c).right i := by
  have ha : c.a < i := by
    by_contra hn
    exact hr ⟨hi, fun h' => (hn h').elim⟩
  have hb : i < c.b := by
    by_contra hn
    exact hr ⟨hi, fun _ h' => (hn h').elim⟩
  rcases lt_or_ge (s.left i - c.δ) (s.left c.a) with hl | hl
  · refine ⟨c.a, ⟨h.first, fun h' => (lt_irrefl _ h').elim⟩, ?_⟩
    simpa only [State.shorten, if_pos ha, if_neg (lt_irrefl c.a), if_neg (not_le.mpr hb),
      if_neg (not_le.mpr h.lt)] using And.intro hl.le (hs.right_mono h.first hi ha.le)
  · have hu : s.right c.b - c.δ ≤ s.right i := by
      by_contra hn
      exact hr ⟨hi, fun _ _ => ⟨hl, (not_le.mp hn).le⟩⟩
    refine ⟨c.b, ⟨h.last, fun _ h' => (lt_irrefl _ h').elim⟩, ?_⟩
    simpa only [State.shorten, if_pos ha, if_pos h.lt, if_neg (not_le.mpr hb),
      if_pos (le_refl c.b)] using And.intro (sub_le_sub_right (hs.left_mono hi h.last hb.le) c.δ) hu

/-- The newest cut is at the head of the list. -/
inductive Trace (site : I → V) (start : State I) : List (Cut I) → State I → Prop where
  | nil : Trace site start [] start
  | step {cs : List (Cut I)} {s : State I} {c : Cut I}
      (prev : Trace site start cs s) (ok : Valid site s c) :
      Trace site start (c :: cs) (s.shorten c)

variable {start : State I} {cs : List (Cut I)}

theorem Trace.good (t : Trace site start cs s) (h : Good site start) : Good site s := by
  induction t with
  | nil => exact h
  | step _ ok ih => exact ok.good ih

theorem Trace.width_eq (t : Trace site start cs s) (i : I) :
    s.width i = start.width i + (cs.map (Cut.contribution i)).sum := by
  induction t with
  | nil => simp
  | step _ ok ih =>
    rw [ok.width_eq, ih, List.map_cons, List.sum_cons]
    linarith

def Cut.pair (c : Cut I) : I × I := (c.a, c.b)

theorem Trace.sealed (t : Trace site start cs s) (hp : (i,j) ∈ cs.map Cut.pair) :
    i < j ∧ s.gap i j ≤ dist (site i) (site j) := by
  induction t with
  | nil => simp at hp
  | step _ ok ih =>
    rw [List.map_cons, List.mem_cons] at hp
    rcases hp with hp | hp
    · simp only [Cut.pair, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      exact ⟨ok.lt, ok.closed.le⟩
    · obtain ⟨hij, hgap⟩ := ih hp
      exact ⟨hij, (ok.gap_mono hij).trans hgap⟩

theorem Trace.nodup (t : Trace site start cs s) : (cs.map Cut.pair).Nodup := by
  induction t with
  | nil => simp
  | step prev ok ih =>
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hmem => ?_, ih⟩
    have hgap := (prev.sealed hmem).2
    linarith only [hgap, ok.size, ok.pos]

theorem Trace.count_le [Fintype I] (t : Trace site start cs s) :
    cs.length ≤ Fintype.card (I × I) := by
  simpa only [List.length_map] using t.nodup.length_le_card

section Ends
variable [BoundedOrder I]

theorem Trace.endpoints (t : Trace site start cs s) :
    s.width ⊥ = start.width ⊥ ∧ s.width ⊤ = start.width ⊤ := by
  induction t with
  | nil => exact ⟨rfl, rfl⟩
  | step _ ok ih =>
    rw [ok.width_eq, ok.width_eq]
    simpa [Cut.contribution] using ih

theorem Trace.span_eq (t : Trace site start cs s) :
    s.span ⊥ ⊤ = start.span ⊥ ⊤ - (cs.map Cut.δ).sum := by
  induction t with
  | nil => simp
  | step _ _ ih =>
    simp only [State.span, State.shorten, if_pos le_top, if_neg (not_lt.mpr bot_le),
      List.map_cons, List.sum_cons] at ih ⊢
    linarith

/-- The total shortening on one chain is at most its initial length
minus the metric distance between its ends. -/
theorem Trace.budget (t : Trace site start cs s) (h : Good site start) :
    (cs.map Cut.δ).sum ≤ start.span ⊥ ⊤ - dist (site ⊥) (site ⊤) := by
  have ho := (t.good h).outer (show (⊥ : I) ≤ ⊤ from bot_le)
  rw [t.span_eq] at ho
  linarith only [ho]

end Ends

/-- Coordinate along the first n steps of a walk. A finite chain can use
any extension of its site sequence past the last occurrence. -/
def coord (p : ℕ → V) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, dist (p k) (p (k+1))

theorem coord_bound (p : ℕ → V) {m n : ℕ} (h : m ≤ n) :
    dist (p m) (p n) ≤ coord p n - coord p m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    have he : coord p (n+1) = coord p n + dist (p n) (p (n+1)) := Finset.sum_range_succ _ n
    linarith only [he, ih, dist_triangle (p m) (p n) (p (n+1))]

def initial (p : ℕ → V) (index : I → ℕ) : State I where
  left i := coord p (index i)
  right i := coord p (index i)
  kept _ := True

theorem initial_good (p : ℕ → V) {index : I → ℕ} (hi : Monotone index) :
    Good (p ∘ index) (initial p index) := by
  have hm : Monotone (coord p ∘ index) := by
    intro i j hij
    exact sub_nonneg.mp (dist_nonneg.trans (coord_bound p (hi hij)))
  exact ⟨fun _ _ hij => coord_bound p (hi hij), fun _ _ _ _ hij => hm hij,
    fun _ _ _ _ hij => hm hij⟩


/-! ## An elementary area-growth estimate

Use the consecutive retained occurrences from the first end of a cut through
the second, inclusive. On this part of the chain record the area contribution
of windows starting in each strip between consecutive left endpoints. Its
integrand is the right endpoint of the next interval minus the starting
coordinate, up to the measure-zero strip boundaries. Subtracting the diagonal
term telescopes. Left endpoints up to the first end are unchanged, and all
strips after the second end simply translate.
-/

/-- Sum of the rectangles before subtracting the diagonal term. -/
def rectangles (l r : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (l (k+1) - l k) * r (k+1)

def stripArea (l r : ℕ → ℝ) (n : ℕ) : ℝ :=
  rectangles l r n + (l 0 ^ 2 - l n ^ 2) / 2

theorem stripArea_eq_sum (l r : ℕ → ℝ) (n : ℕ) :
    stripArea l r n = ∑ k ∈ Finset.range n,
      ((l (k+1) - l k) * r (k+1) + (l k ^ 2 - l (k+1) ^ 2) / 2) := by
  induction n with
  | zero => simp [stripArea, rectangles]
  | succ n ih =>
    simp only [stripArea, rectangles, Finset.sum_range_succ] at ih ⊢
    linarith only [ih]

/-- Clamping each shifted left endpoint at the first endpoint and each right
endpoint at the shifted last endpoint keeps the sequences ordered. -/
def State.clipL (s : State I) (c : Cut I) (i : I) : ℝ :=
  max (s.left c.a) (s.left i - c.δ)

def State.clipR (s : State I) (c : Cut I) (i : I) : ℝ :=
  min (s.right c.b - c.δ) (s.right i)

theorem Good.clip_mono (hs : Good site s) (c : Cut I) (hi : s.kept i)
    (hj : s.kept j) (hij : i ≤ j) :
    s.clipL c i ≤ s.clipL c j ∧ s.clipR c i ≤ s.clipR c j :=
  ⟨max_le_max le_rfl (sub_le_sub_right (hs.left_mono hi hj hij) _),
    min_le_min le_rfl (hs.right_mono hi hj hij)⟩

private theorem Valid.bridge (h : Valid site s c) :
    s.right c.a ≤ s.left c.b - c.δ := by
  have hδ := h.size
  unfold State.gap at hδ
  linarith only [hδ, dist_nonneg (x := site c.a) (y := site c.b)]

theorem Valid.clip_eq (h : Valid site s c) (hs : Good site s)
    (hi : (s.shorten c).kept i) (ha : c.a ≤ i) (hb : i ≤ c.b) :
    s.clipL c i = (s.shorten c).left i ∧ s.clipR c i = (s.shorten c).right i := by
  have hl := (hs.ordered c.a).trans h.bridge
  have hr := h.bridge.trans (sub_le_sub_right (hs.ordered c.b) _)
  simp only [State.clipL, State.clipR, State.shorten]
  rcases ha.eq_or_lt with rfl | ha'
  · rw [if_neg (lt_irrefl c.a), if_neg (not_le.mpr h.lt), max_eq_left (sub_le_self _ h.pos.le),
      min_eq_right hr]
    exact ⟨rfl,rfl⟩
  rcases hb.eq_or_lt with rfl | hb'
  · rw [if_pos h.lt, if_pos (le_refl _), max_eq_right hl, min_eq_left (sub_le_self _ h.pos.le)]
    exact ⟨rfl,rfl⟩
  · obtain ⟨hl', hr'⟩ := hi.2 ha' hb'
    rw [if_pos ha', if_neg (not_le.mpr hb'), max_eq_right hl', min_eq_right hr']
    exact ⟨rfl,rfl⟩

/-- Every clipped interval contains a surviving interval. Hence clipping has
the same effect on empty windows as dropping the removed sites. -/
theorem Valid.clip_contains (h : Valid site s c) (hs : Good site s)
    (hi : s.kept i) (ha : c.a ≤ i) (hb : i ≤ c.b) :
    ∃ j, c.a ≤ j ∧ j ≤ c.b ∧ (s.shorten c).kept j ∧
      s.clipL c i ≤ (s.shorten c).left j ∧ (s.shorten c).right j ≤ s.clipR c i := by
  by_cases hl : s.left i - c.δ ≤ s.left c.a
  · refine ⟨c.a, le_rfl, h.lt.le, ⟨h.first, fun h' => (lt_irrefl _ h').elim⟩, ?_⟩
    have hr := h.bridge.trans (sub_le_sub_right (hs.ordered c.b) _)
    simp only [State.clipL, State.clipR, State.shorten, if_neg (lt_irrefl c.a),
      if_neg (not_le.mpr h.lt), max_eq_left hl]
    exact ⟨le_rfl, le_min hr (hs.right_mono h.first hi ha)⟩
  by_cases hr : s.right c.b - c.δ ≤ s.right i
  · refine ⟨c.b, h.lt.le, le_rfl, ⟨h.last, fun _ h' => (lt_irrefl _ h').elim⟩, ?_⟩
    simp only [State.clipL, State.clipR, State.shorten, if_pos h.lt,
      if_pos (le_refl c.b), min_eq_left hr]
    exact ⟨max_le ((hs.ordered c.a).trans h.bridge)
      (sub_le_sub_right (hs.left_mono hi h.last hb) _), le_rfl⟩
  have hk : (s.shorten c).kept i := ⟨hi, fun _ _ => ⟨(not_le.mp hl).le, (not_le.mp hr).le⟩⟩
  have he := h.clip_eq hs hk ha hb
  exact ⟨i, ha, hb, hk, he.1.le, he.2.ge⟩

/-- If left-end losses increase from zero to δ, and the right endpoints
do not increase, the rectangle sum decreases by at least δ times the
first right endpoint. This uses no differentiability or integration. -/
theorem rectangles_bound {l r l' r' : ℕ → ℝ} {n : ℕ}
    (h₀ : l' 0 = l 0)
    (hl : ∀ i < n, l' i ≤ l' (i+1))
    (he : ∀ i < n, l i - l' i ≤ l (i+1) - l' (i+1))
    (hr : ∀ i < n, r 0 ≤ r (i+1))
    (hd : ∀ i < n, r' (i+1) ≤ r (i+1)) :
    rectangles l' r' n + (l n - l' n) * r 0 ≤ rectangles l r n := by
  suffices ∀ m ≤ n,
      rectangles l' r' m + (l m - l' m) * r 0 ≤ rectangles l r m from this n le_rfl
  intro m
  induction m with
  | zero => simp [rectangles, h₀]
  | succ m ih =>
    intro hmn
    have hf : m < n := hmn
    have hprev := ih (Nat.le_of_lt hf)
    have h₁ := mul_nonneg (sub_nonneg.mpr (hl m hf)) (sub_nonneg.mpr (hd m hf))
    have h₂ := mul_nonneg (sub_nonneg.mpr (he m hf)) (sub_nonneg.mpr (hr m hf))
    simp only [rectangles, Finset.sum_range_succ] at hprev ⊢
    linarith only [hprev, h₁, h₂]

/-- The elementary area estimate for the two shortening rules. The sequence
p lists the retained positions on the affected segment in increasing order.
A far-field strip contributes the same area before and after translation. -/
theorem Valid.area_growth (h : Valid site s c) (hs : Good site s)
    (p : ℕ → I) (n : ℕ) (ha : p 0 = c.a) (hb : p n = c.b)
    (hk : ∀ i ≤ n, s.kept (p i)) (hp : ∀ i < n, p i ≤ p (i+1)) :
    stripArea (s.clipL c ∘ p) (s.clipR c ∘ p) n ≤
      stripArea (s.left ∘ p) (s.right ∘ p) n + dist (site c.a) (site c.b) * c.δ + c.δ ^ 2 / 2 := by
  have h₀ : (s.clipL c ∘ p) 0 = (s.left ∘ p) 0 := by
    simp only [Function.comp_apply, State.clipL, ha, max_eq_left (sub_le_self _ h.pos.le)]
  have hn : (s.clipL c ∘ p) n = (s.left ∘ p) n - c.δ := by
    simp only [Function.comp_apply, State.clipL, hb, max_eq_right ((hs.ordered c.a).trans h.bridge)]
  have hsum : rectangles (s.clipL c ∘ p) (s.clipR c ∘ p) n +
      ((s.left ∘ p) n - (s.clipL c ∘ p) n) * (s.right ∘ p) 0 ≤
      rectangles (s.left ∘ p) (s.right ∘ p) n := by
    apply rectangles_bound h₀
    · intro i hi
      exact (hs.clip_mono c (hk i hi.le) (hk (i+1) hi) (hp i hi)).1
    · intro i hi
      have hm := hs.left_mono (hk i hi.le) (hk (i+1) hi) (hp i hi)
      simp only [Function.comp_apply, State.clipL]
      simp only [max_def]
      split <;> split <;> linarith
    · intro i hi
      have hf : ∀ j ≤ n, p 0 ≤ p j := by
        intro j
        induction j with
        | zero => intro _; exact le_rfl
        | succ j ih => intro hj; exact (ih (Nat.le_of_lt hj)).trans (hp j hj)
      exact hs.right_mono (hk 0 (Nat.zero_le _)) (hk (i+1) hi) (hf (i+1) hi)
    · intro i _
      exact min_le_right _ _
  unfold stripArea
  rw [hn] at hsum
  rw [h₀, hn]
  have hδ := h.size
  simp only [Function.comp_apply, ha, hb, State.gap] at hδ hsum ⊢
  linarith only [hsum, congrArg (fun z : ℝ => z * c.δ) hδ]


/-- Sum the per-chain credits. Different chains may use different index types. -/
theorem total_budget {J : Type*} {P : J → Type*}
    [∀ j, LinearOrder (P j)] [∀ j, BoundedOrder (P j)]
    (chains : Finset J) (paths : ∀ j, P j → V)
    (init final : ∀ j, State (P j)) (cuts : ∀ j, List (Cut (P j)))
    (h : ∀ j ∈ chains, Good (paths j) (init j))
    (t : ∀ j ∈ chains, Trace (paths j) (init j) (cuts j) (final j)) :
    (∑ j ∈ chains, ((cuts j).map Cut.δ).sum) ≤
      (∑ j ∈ chains, (init j).span ⊥ ⊤) - ∑ j ∈ chains, dist (paths j ⊥) (paths j ⊤) := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun j hj => (t j hj).budget (h j hj))

/-- Any rule for selecting violations terminates in a state without an
eligible move. The state may carry additional changing data, such as the
energy, height or component membership, in addition to the intervals. -/
theorem exhaust [Fintype I] {X : Type*} (site : I → V) (geom : X → State I)
    (move : X → Cut I → X → Prop)
    (valid : ∀ x c y, move x c y → Valid site (geom x) c ∧ geom y = (geom x).shorten c)
    (x₀ : X) :
    ∃ y cs, Relation.ReflTransGen (fun x y => ∃ c, move x c y) x₀ y ∧
      Trace site (geom x₀) cs (geom y) ∧ ∀ c z, ¬ move y c z := by
  let N := Fintype.card (I × I)
  let R := fun x y => ∃ c, move x c y
  suffices ∀ k : ℕ, ∀ x cs, Relation.ReflTransGen R x₀ x →
      Trace site (geom x₀) cs (geom x) → N < cs.length + k →
      ∃ y ds, Relation.ReflTransGen R x₀ y ∧ Trace site (geom x₀) ds (geom y) ∧
        ∀ c z, ¬ move y c z by
    exact this (N+1) x₀ [] .refl .nil (by simp)
  intro k
  induction k with
  | zero =>
    intro x cs _ t hk
    exact (not_lt_of_ge t.count_le (by simpa [N] using hk)).elim
  | succ k ih =>
    intro x cs hx t hk
    by_cases ht : ∃ c z, move x c z
    · obtain ⟨cut,z,hm⟩ := ht
      have hv := valid x cut z hm
      apply ih z (cut :: cs) (hx.tail (show R x z from ⟨cut, hm⟩))
      · rw [hv.2]
        exact .step t hv.1
      · simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1 k] using hk
    · exact ⟨x,cs,hx,t,fun c z hm => ht ⟨c,z,hm⟩⟩


/-- Splitting a list of retained sites at one of its occurrences preserves
the sum of its strip contributions. -/
theorem stripArea_split (l r : ℕ → ℝ) (m n : ℕ) :
    stripArea l r (m+n) = stripArea l r m +
      stripArea (fun i => l (m+i)) (fun i => r (m+i)) n := by
  simp only [stripArea_eq_sum, Finset.sum_range_add, Nat.add_assoc]

/-- Simultaneously translating all coordinates leaves the area unchanged. -/
theorem stripArea_shift {l r l' r' : ℕ → ℝ} {n : ℕ} (δ : ℝ)
    (h : ∀ i ≤ n, l' i = l i - δ ∧ r' i = r i - δ) :
    stripArea l' r' n = stripArea l r n := by
  simp only [stripArea_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [(h i hi'.le).1, (h (i+1) hi').1, (h (i+1) hi').2]
  ring

theorem stripArea_congr {l r l' r' : ℕ → ℝ} {n : ℕ}
    (h : ∀ i ≤ n, l' i = l i ∧ r' i = r i) :
    stripArea l' r' n = stripArea l r n := by
  apply stripArea_shift 0
  simpa only [sub_zero] using h

/-- Geometry for area computations using the old list of retained sites.
The intervals strictly outside the cut are shifted as usual. -/
def State.display (s : State I) (c : Cut I) : State I where
  left i := if i < c.a then s.left i else s.clipL c i
  right i := if c.b < i then s.right i - c.δ else s.clipR c i
  kept := s.kept

theorem Valid.before (h : Valid site s c) (hs : Good site s)
    (hi : s.kept i) (ha : i ≤ c.a) :
    (s.display c).left i = s.left i ∧ (s.display c).right i = s.right i := by
  have hl := (sub_le_self (s.left i) h.pos.le).trans (hs.left_mono hi h.first ha)
  have hr := (hs.right_mono hi h.first ha).trans
    (h.bridge.trans (sub_le_sub_right (hs.ordered c.b) _))
  simp only [State.display, State.clipL, State.clipR, if_neg (not_lt.mpr (ha.trans h.lt.le)),
    min_eq_right hr, max_eq_left hl]
  refine ⟨?_, True.intro⟩
  split
  next => exact rfl
  next he => rw [le_antisymm ha (not_lt.mp he)]

theorem Valid.after (h : Valid site s c) (hs : Good site s)
    (hi : s.kept i) (hb : c.b ≤ i) :
    (s.display c).left i = s.left i - c.δ ∧ (s.display c).right i = s.right i - c.δ := by
  have hl := (hs.ordered c.a).trans
    (h.bridge.trans (sub_le_sub_right (hs.left_mono h.last hi hb) _))
  have hr := (sub_le_self (s.right c.b) h.pos.le).trans (hs.right_mono h.last hi hb)
  simp only [State.display, State.clipL, State.clipR, if_neg (not_lt.mpr (h.lt.le.trans hb)),
    max_eq_right hl, min_eq_left hr]
  refine ⟨True.intro, ?_⟩
  split
  next => exact rfl
  next he => rw [le_antisymm hb (not_lt.mp he)]

theorem State.between (s : State I) (c : Cut I) (ha : c.a ≤ i) (hb : i ≤ c.b) :
    (s.display c).left i = s.clipL c i ∧ (s.display c).right i = s.clipR c i := by
  simp [State.display, not_lt.mpr ha, not_lt.mpr hb]

theorem Valid.display_eq (h : Valid site s c) (hs : Good site s)
    (hi : (s.shorten c).kept i) :
    (s.display c).left i = (s.shorten c).left i ∧
      (s.display c).right i = (s.shorten c).right i := by
  rcases lt_or_ge i c.a with ha | ha
  · simpa only [State.shorten, if_neg (not_lt.mpr ha.le),
      if_neg (not_le.mpr (ha.trans h.lt))] using h.before hs hi.1 ha.le
  rcases lt_or_ge c.b i with hb | hb
  · simpa only [State.shorten, if_pos hb.le, if_pos (h.lt.trans hb)] using h.after hs hi.1 hb.le
  · rw [(s.between c ha hb).1, (s.between c ha hb).2]
    exact h.clip_eq hs hi ha hb

/-- The displayed representation on the old list and the actual shortened
representation on the new list give exactly the same empty windows. -/
theorem Valid.window_iff (h : Valid site s c) (hs : Good site s)
    {u v : I} (hu : u ≤ c.a) (hv : c.b ≤ v) (y z : ℝ) :
    (∃ i, u ≤ i ∧ i ≤ v ∧ (s.display c).kept i ∧
      y ≤ (s.display c).left i ∧ (s.display c).right i ≤ z) ↔
    (∃ i, u ≤ i ∧ i ≤ v ∧ (s.shorten c).kept i ∧
      y ≤ (s.shorten c).left i ∧ (s.shorten c).right i ≤ z) := by
  constructor
  · rintro ⟨i,ui,iv,hi,hy,hz⟩
    by_cases hk : (s.shorten c).kept i
    · rw [(h.display_eq hs hk).1] at hy
      rw [(h.display_eq hs hk).2] at hz
      exact ⟨i, ui, iv, hk, hy, hz⟩
    have ha : c.a ≤ i := by
      by_contra hn
      exact hk ⟨hi, fun h' => (hn h'.le).elim⟩
    have hb : i ≤ c.b := by
      by_contra hn
      exact hk ⟨hi, fun _ h' => (hn h'.le).elim⟩
    obtain ⟨j,ha',hb',hj,hl,hr⟩ := h.clip_contains hs hi ha hb
    rw [(s.between c ha hb).1] at hy
    rw [(s.between c ha hb).2] at hz
    exact ⟨j, hu.trans ha', hb'.trans hv, hj, hy.trans hl, hr.trans hz⟩
  · rintro ⟨i,ui,iv,hi,hy,hz⟩
    refine ⟨i, ui, iv, hi.1, ?_⟩
    rw [(h.display_eq hs hi).1, (h.display_eq hs hi).2]
    exact ⟨hy, hz⟩

/-- The area estimate for a full run, including the unaffected strips on
the left and the translated strips on the right. The cut ends appear at
positions m and m+n in the pre-update list. -/
theorem Valid.run_area_growth (h : Valid site s c) (hs : Good site s)
    (p : ℕ → I) (m n k : ℕ) (ha : p m = c.a) (hb : p (m+n) = c.b)
    (hk : ∀ i ≤ m+n+k, s.kept (p i)) (hp : Monotone p) :
    stripArea ((s.display c).left ∘ p) ((s.display c).right ∘ p) (m+n+k) ≤
      stripArea (s.left ∘ p) (s.right ∘ p) (m+n+k) +
        dist (site c.a) (site c.b) * c.δ + c.δ ^ 2 / 2 := by
  have hl : stripArea ((s.display c).left ∘ p) ((s.display c).right ∘ p) m =
      stripArea (s.left ∘ p) (s.right ∘ p) m := by
    apply stripArea_congr
    intro i hi
    exact h.before hs (hk i (by omega)) ((hp hi).trans_eq ha)
  have hr : stripArea (fun i => (s.display c).left (p (m+n+i)))
      (fun i => (s.display c).right (p (m+n+i))) k =
      stripArea (fun i => s.left (p (m+n+i))) (fun i => s.right (p (m+n+i))) k := by
    apply stripArea_shift c.δ
    intro i hi
    apply h.after hs (hk _ (by omega))
    rw [← hb]
    exact hp (by omega)
  let q := fun i => p (m+i)
  have hm : stripArea ((s.display c).left ∘ q) ((s.display c).right ∘ q) n =
      stripArea (s.clipL c ∘ q) (s.clipR c ∘ q) n := by
    apply stripArea_congr
    intro i hi
    apply s.between
    · rw [← ha]
      exact hp (by omega)
    · rw [← hb]
      exact hp (by omega)
  have he := h.area_growth hs q n ha hb (fun i _ => hk (m+i) (by omega))
    (fun i _ => hp (Nat.add_le_add_left (Nat.le_succ i) m))
  rw [stripArea_split _ _ (m+n) k, stripArea_split _ _ (m+n) k,
    stripArea_split _ _ m n, stripArea_split _ _ m n]
  rw [hl]
  simp only [Function.comp_apply]
  rw [hr]
  change _ + stripArea ((s.display c).left ∘ q) ((s.display c).right ∘ q) n + _ ≤ _
  rw [hm]
  simp only [Function.comp_def, q] at he ⊢
  linarith only [he]


theorem Valid.contribution_bounds (h : Valid site s c) (i : I) :
    0 ≤ Cut.contribution i c ∧ Cut.contribution i c ≤ c.δ := by
  unfold Cut.contribution
  split
  · exact ⟨h.pos.le, le_rfl⟩
  · exact ⟨le_rfl, h.pos.le⟩

theorem Valid.display_ordered (h : Valid site s c) (hs : Good site s)
    (hi : s.kept i) : (s.display c).left i ≤ (s.display c).right i := by
  rcases le_total i c.a with ha | ha
  · rw [(h.before hs hi ha).1, (h.before hs hi ha).2]
    exact hs.ordered i
  rcases le_total c.b i with hb | hb
  · rw [(h.after hs hi hb).1, (h.after hs hi hb).2]
    exact sub_le_sub_right (hs.ordered i) _
  · rw [(s.between c ha hb).1, (s.between c ha hb).2]
    obtain ⟨j,_,_,_,hl,hr⟩ := h.clip_contains hs hi ha hb
    exact hl.trans (((h.good hs).ordered j).trans hr)

theorem Valid.display_mono (h : Valid site s c) (hs : Good site s)
    (hi : s.kept i) (hj : s.kept j) (hij : i ≤ j) :
    (s.display c).left i ≤ (s.display c).left j ∧
    (s.display c).right i ≤ (s.display c).right j := by
  simp only [State.display]
  constructor
  · by_cases ha : i < c.a
    · rw [if_pos ha]
      split
      next => exact hs.left_mono hi hj hij
      next => exact (hs.left_mono hi h.first ha.le).trans (le_max_left _ _)
    · rw [if_neg ha, if_neg (not_lt.mpr ((not_lt.mp ha).trans hij))]
      exact (hs.clip_mono c hi hj hij).1
  · by_cases hb : c.b < j
    · rw [if_pos hb]
      split
      next => exact sub_le_sub_right (hs.right_mono hi hj hij) _
      next => exact (min_le_left _ _).trans (sub_le_sub_right (hs.right_mono h.last hj hb.le) _)
    · rw [if_neg hb, if_neg (not_lt.mpr (hij.trans (not_lt.mp hb)))]
      exact (hs.clip_mono c hi hj hij).2

theorem stripArea_nonneg {l r : ℕ → ℝ} {n : ℕ}
    (h : ∀ i < n, l i ≤ l (i+1) ∧ l (i+1) ≤ r (i+1)) :
    0 ≤ stripArea l r n := by
  rw [stripArea_eq_sum]
  refine Finset.sum_nonneg ?_
  intro i hi
  obtain ⟨hl,hr⟩ := h i (Finset.mem_range.mp hi)
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr),
    sq_nonneg (l (i+1) - l i)]

theorem Valid.display_area_nonneg (h : Valid site s c) (hs : Good site s)
    (p : ℕ → I) (n : ℕ) (hk : ∀ i ≤ n, s.kept (p i)) (hp : Monotone p) :
    0 ≤ stripArea ((s.display c).left ∘ p) ((s.display c).right ∘ p) n := by
  refine stripArea_nonneg ?_
  intro i hi
  exact ⟨(h.display_mono hs (hk _ hi.le) (hk _ hi) (hp (Nat.le_succ i))).1,
    h.display_ordered hs (hk _ hi)⟩

/-- The one new strip at a join is a triangle of area w²/2. -/
theorem stripArea_join (l r : ℕ → ℝ) (m n : ℕ) (w : ℝ)
    (h : r (m+1) = l (m+1)) (hw : l (m+1) - l m = w) :
    stripArea l r (m+1+n) = stripArea l r m +
      stripArea (fun i => l (m+1+i)) (fun i => r (m+1+i)) n + w ^ 2 / 2 := by
  have hg : stripArea (fun i => l (m+i)) (fun i => r (m+i)) 1 = w ^ 2 / 2 := by
    simp only [stripArea, rectangles, Finset.sum_range_one, Nat.zero_add, Nat.add_zero, h, ← hw]
    ring
  rw [stripArea_split _ _ (m+1) n, stripArea_split _ _ m 1, hg]
  exact add_right_comm _ _ _

/-- If the two positions have never been separated from their respective
sides of a run boundary, they stay retained with their initial widths and
their initial gap. -/
theorem Trace.boundary (t : Trace site start cs s) (hij : i ≤ j)
    (hi : start.kept i) (hj : start.kept j)
    (sep : ∀ d ∈ cs, d.b ≤ i ∨ j ≤ d.a) :
    s.kept i ∧ s.kept j ∧ s.width i = start.width i ∧
      s.width j = start.width j ∧ s.gap i j = start.gap i j := by
  induction t with
  | nil => exact ⟨hi,hj,rfl,rfl,rfl⟩
  | @step cs s c _ ok ih =>
    obtain ⟨hki,hkj,hwi,hwj,hgap⟩ := ih (fun d hd => sep d (List.mem_cons_of_mem _ hd))
    have stay : ∀ k, s.kept k → (c.b ≤ k ∨ k ≤ c.a) →
        (s.shorten c).kept k ∧ (s.shorten c).width k = s.width k := by
      intro k hk hk'
      have no : ¬ (c.a < k ∧ k < c.b) := by
        rintro ⟨ha,hb⟩
        exact hk'.elim (not_le.mpr hb) (not_le.mpr ha)
      refine ⟨⟨hk,fun ha hb => (no ⟨ha,hb⟩).elim⟩, ?_⟩
      rw [ok.width_eq, Cut.contribution, if_neg no, add_zero]
    have hs := sep c List.mem_cons_self
    have h₁ := stay i hki (hs.imp_right hij.trans)
    have h₂ := stay j hkj (hs.imp_left (fun h => h.trans hij))
    refine ⟨h₁.1, h₂.1, h₁.2.trans hwi, h₂.2.trans hwj, ?_⟩
    rw [← hgap]
    rcases hs with hb | ha
    · simp only [State.gap, State.shorten, if_pos hb, if_pos (ok.lt.trans_le (hb.trans hij))]
      ring
    · simp only [State.gap, State.shorten, if_neg (not_lt.mpr ha),
        if_neg (not_le.mpr ((hij.trans ha).trans_lt ok.lt))]


/-- The surviving subsequence of a list indexed from 0 through n, assuming
both ends survive. Positions beyond m have no significance. -/
structure Compression (K : ℕ → Prop) (n m : ℕ) (q : ℕ → ℕ) : Prop where
  first : q 0 = 0
  last : q m = n
  mono : Monotone q
  strict : ∀ i < m, q i < q (i+1)
  kept : ∀ i ≤ m, K (q i)
  skip : ∀ i < m, ∀ j, q i < j → j < q (i+1) → ¬ K j

theorem exists_compression (K : ℕ → Prop) (n : ℕ) (h₀ : K 0) (hn : K n) :
    ∃ m q, Compression K n m q := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | n
    · exact ⟨0, fun _ => 0, rfl, rfl, monotone_const, by simp, fun _ _ => h₀, by simp⟩
    let A := (Finset.range (n+1)).filter K
    have hA : A.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h₀⟩⟩
    let j := A.max' hA
    have hj : j < n+1 ∧ K j := by
      have h' := Finset.mem_filter.mp (A.max'_mem hA)
      exact ⟨Finset.mem_range.mp h'.1,h'.2⟩
    obtain ⟨m,q,hq⟩ := ih j hj.1 hj.2
    refine ⟨m+1, fun i => if i ≤ m then q i else n+1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [if_pos (Nat.zero_le m)] using hq.first
    · simp
    · intro i k hik
      dsimp only
      split
      next hi =>
        split
        next => exact hq.mono hik
        next => exact (hq.mono hi).trans (hq.last.le.trans hj.1.le)
      next hi => rw [if_neg (fun h => hi (hik.trans h))]
    · intro i hi
      rw [if_pos (show i ≤ m from Nat.le_of_lt_succ hi)]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with him | rfl
      · rw [if_pos (show i+1 ≤ m from him)]
        exact hq.strict i him
      · simpa [hq.last] using hj.1
    · intro i _
      split
      next hi => exact hq.kept i hi
      next => exact hn
    · intro i hi
      rw [if_pos (show i ≤ m from Nat.le_of_lt_succ hi)]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with him | rfl
      · rw [if_pos (show i+1 ≤ m from him)]
        exact hq.skip i him
      · rw [if_neg (Nat.not_succ_le_self _), hq.last]
        intro u hju hun hu
        have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hun, hu⟩
        exact (not_le.mpr hju) (A.le_max' _ huA)

private theorem rectangle_block (l r : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b)
    (hl : ∀ i j, a ≤ i → i ≤ j → j ≤ b → l i ≤ l j)
    (he : ∀ i, a < i → i < b → l i = l a ∨ r i = r b) :
    rectangles l r b = rectangles l r a + (l b - l a) * r b := by
  suffices ∀ k, a ≤ k → k ≤ b →
      rectangles l r k = rectangles l r a + (l k - l a) * r b from this b hab le_rfl
  intro k hak
  induction k,hak using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    intro hkb
    have hstep : rectangles l r (k+1) =
        rectangles l r k + (l (k+1) - l k) * r (k+1) := Finset.sum_range_succ _ k
    rw [hstep, ih (Nat.le_of_succ_le hkb)]
    have hdisj : l (k+1) = l a ∨ r (k+1) = r b := by
      rcases hkb.eq_or_lt with h | h
      · exact Or.inr (congrArg r h)
      · exact he (k+1) (Nat.lt_succ_of_le hk) h
    rcases hdisj with hl' | hr'
    · have hmid : l k = l a :=
        le_antisymm ((hl k _ hk (Nat.le_succ k) hkb).trans_eq hl')
          (hl a k le_rfl hk (Nat.le_of_succ_le hkb))
      rw [hl', hmid]
      ring
    · rw [hr']
      ring

/-- Deleting intermediate intervals with duplicate left or right endpoints
preserves the rectangle sum and therefore the area. -/
theorem Compression.area {K : ℕ → Prop} {n m : ℕ} {q : ℕ → ℕ} (hq : Compression K n m q)
    (l r : ℕ → ℝ) (hl : ∀ i j, i ≤ j → j ≤ n → l i ≤ l j)
    (he : ∀ i < m, ∀ j, q i < j → j < q (i+1) → l j = l (q i) ∨ r j = r (q (i+1))) :
    stripArea (l ∘ q) (r ∘ q) m = stripArea l r n := by
  have hr : ∀ k ≤ m, rectangles (l ∘ q) (r ∘ q) k = rectangles l r (q k) := by
    intro k
    induction k with
    | zero => simp [rectangles, hq.first]
    | succ k ih =>
      intro hk
      have hn := (hq.mono hk).trans_eq hq.last
      have hstep : rectangles (l ∘ q) (r ∘ q) (k+1) =
          rectangles (l ∘ q) (r ∘ q) k + (l (q (k+1)) - l (q k)) * r (q (k+1)) :=
        Finset.sum_range_succ _ k
      rw [hstep, ih (Nat.le_of_succ_le hk)]
      exact (rectangle_block l r (q k) (q (k+1)) (hq.strict k hk).le
        (fun i j _ hij hj => hl i j hij (hj.trans hn)) (he k hk)).symm
  simp only [stripArea, hr m le_rfl, Function.comp_apply, hq.first, hq.last]


/-- Every formerly retained interval deleted by the current cut has a
repeated left or right coordinate in the displayed representation. -/
theorem Valid.display_compress (h : Valid site s c) (hs : Good site s)
    (p : ℕ → I) (N : ℕ) (hk : ∀ i ≤ N, s.kept (p i)) (hp : Monotone p)
    {a b : ℕ} (ha : p a = c.a) (hb : p b = c.b)
    {m : ℕ} {q : ℕ → ℕ} (hq : Compression (fun i => (s.shorten c).kept (p i)) N m q) :
    stripArea ((s.display c).left ∘ p ∘ q) ((s.display c).right ∘ p ∘ q) m =
      stripArea ((s.display c).left ∘ p) ((s.display c).right ∘ p) N := by
  apply hq.area ((s.display c).left ∘ p) ((s.display c).right ∘ p)
  · intro i j hij hj
    exact (h.display_mono hs (hk i (hij.trans hj)) (hk j hj) (hp hij)).1
  intro i hi j hij hji
  have ht := (hq.mono (show i+1 ≤ m from hi)).trans_eq hq.last
  have hu := hij.le.trans (hji.le.trans ht)
  have hs' := hk j (hji.le.trans ht)
  have hdrop := hq.skip i hi j hij hji
  have hja : c.a < p j := by
    by_contra hn
    exact hdrop ⟨hs',fun h' => (hn h').elim⟩
  have hjb : p j < c.b := by
    by_contra hn
    exact hdrop ⟨hs',fun _ h' => (hn h').elim⟩
  have ham : p a < p j := ha.symm ▸ hja
  have hbm : p j < p b := hb.symm ▸ hjb
  have hai : a ≤ q i := by
    by_contra hn
    have haj := lt_of_not_ge (fun hj => (not_le.mpr ham) (hp hj))
    apply hq.skip i hi a (not_le.mp hn) (haj.trans hji)
    rw [ha]
    exact ⟨h.first,fun h' => (lt_irrefl _ h').elim⟩
  have hbi : q (i+1) ≤ b := by
    by_contra hn
    have hjb' := lt_of_not_ge (fun hj => (not_le.mpr hbm) (hp hj))
    apply hq.skip i hi b (hij.trans hjb') (not_le.mp hn)
    rw [hb]
    exact ⟨h.last,fun _ h' => (lt_irrefl _ h').elim⟩
  have hi₁ := (h.display_mono hs (hk _ hu) hs' (hp hij.le)).1
  have hi₂ := (h.display_mono hs hs' (hk _ ht) (hp hji.le)).2
  have hleft := ha.ge.trans (hp hai)
  have hright := (hp hbi).trans_eq hb
  simp only [Function.comp_apply]
  by_cases hl : s.left c.a ≤ s.left (p j) - c.δ
  · have hr : s.right c.b - c.δ ≤ s.right (p j) := by
      by_contra hn
      exact hdrop ⟨hs',fun _ _ => ⟨hl, (not_le.mp hn).le⟩⟩
    refine Or.inr (le_antisymm hi₂ ?_)
    rw [(s.between c hja.le hjb.le).2, (s.between c (hja.le.trans (hp hji.le)) hright).2,
      State.clipR, State.clipR, min_eq_left hr]
    exact min_le_left _ _
  · refine Or.inl (le_antisymm ?_ hi₁)
    rw [(s.between c hja.le hjb.le).1, (s.between c hleft ((hp hij.le).trans hjb.le)).1,
      State.clipL, State.clipL, max_eq_left (not_le.mp hl).le]
    exact le_max_left _ _


/-- The area on the filtered list agrees exactly with that on the displayed
list, including strips abutting a deleted site. -/
theorem Valid.compression_eq (h : Valid site s c) (hs : Good site s)
    (p : ℕ → I) (N : ℕ) (hk : ∀ i ≤ N, s.kept (p i)) (hp : Monotone p)
    {a b : ℕ} (ha : p a = c.a) (hb : p b = c.b)
    {m : ℕ} {q : ℕ → ℕ} (hq : Compression (fun i => (s.shorten c).kept (p i)) N m q) :
    stripArea ((s.shorten c).left ∘ p ∘ q) ((s.shorten c).right ∘ p ∘ q) m =
      stripArea ((s.display c).left ∘ p) ((s.display c).right ∘ p) N := by
  rw [← h.display_compress hs p N hk hp ha hb hq]
  symm
  exact stripArea_congr (fun i hi => h.display_eq hs (hq.kept i hi))

/-- The full shortening update. The new ordered list consists of exactly
the surviving positions. Its finite strip area satisfies the growth lemma. -/
theorem Valid.compressed_area_growth (h : Valid site s c) (hs : Good site s)
    (p : ℕ → I) (m n k : ℕ) (ha : p m = c.a) (hb : p (m+n) = c.b)
    (hk : ∀ i ≤ m+n+k, s.kept (p i)) (hp : Monotone p) :
    ∃ t q, Compression (fun i => (s.shorten c).kept (p i)) (m+n+k) t q ∧
      stripArea ((s.shorten c).left ∘ p ∘ q) ((s.shorten c).right ∘ p ∘ q) t ≤
        stripArea (s.left ∘ p) (s.right ∘ p) (m+n+k) +
          dist (site c.a) (site c.b) * c.δ + c.δ ^ 2 / 2 := by
  have hleft : (s.shorten c).kept (p 0) :=
    ⟨hk 0 (Nat.zero_le _), fun h' => (not_lt.mpr ((hp (Nat.zero_le m)).trans_eq ha) h').elim⟩
  have hright : (s.shorten c).kept (p (m+n+k)) :=
    ⟨hk _ le_rfl, fun _ h' => (not_lt.mpr (hb.ge.trans (hp (Nat.le_add_right _ _))) h').elim⟩
  obtain ⟨t,q,hq⟩ := exists_compression (fun i => (s.shorten c).kept (p i)) (m+n+k) hleft hright
  refine ⟨t,q,hq,?_⟩
  rw [h.compression_eq hs p _ hk hp ha hb hq]
  exact h.run_area_growth hs p m n k ha hb hk hp

/-- Local shortening credit on a segment enclosing the selected pair. -/
theorem State.span_shrinks (s : State I) (hi : i ≤ c.a) (hj : c.b ≤ j) :
    (s.shorten c).span i j = s.span i j - c.δ := by
  simp only [State.span, State.shorten, if_pos hj, if_neg (not_lt.mpr hi)]
  exact sub_right_comm _ _ _

theorem Valid.covers (h : Valid site s c) (hs : Good site s)
    (hi : i ≤ c.a) (hj : c.b ≤ j) :
    dist (site i) (site j) ≤ s.span i j - c.δ := by
  rw [← s.span_shrinks hi hj]
  exact (h.good hs).outer (hi.trans (h.lt.le.trans hj))

end OrdinalMST.Shortening
