import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Relation
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Connectivity and labels immediately before a Kruskal merge

A full order gives a rank to each unordered pair. Neither distinctness of
ranks nor positivity of distances between distinct sites is needed here.
We prove the labels lemma of Section 2 of the ordinal MST draft by taking
local maxima over processed edges instead of maximizing over walks.
-/

namespace OrdinalMST

variable {V : Type*}

/-- Connectivity through all pairs processed strictly before rank p.
Loops make no difference to the reflexive closure. -/
def Before (rank : V → V → ℕ) (p : ℕ) : V → V → Prop :=
  Relation.ReflTransGen (fun i j => rank i j < p)

/-- A pair joins different components of the processed graph. -/
def Accepted (rank : V → V → ℕ) (x y : V) : Prop :=
  ¬ Before rank (rank x y) x y

/-- Connectivity through only the pairs that were accepted. -/
def ForestConnected (rank : V → V → ℕ) (p : ℕ) : V → V → Prop :=
  Relation.ReflTransGen (fun i j => rank i j < p ∧ Accepted rank i j)

variable {rank : V → V → ℕ} {p q : ℕ} {x y u : V}

theorem Before.mono (h : Before rank p x u) (hpq : p ≤ q) : Before rank q x u :=
  Relation.ReflTransGen.mono (fun _ _ e => lt_of_lt_of_le e hpq) h

theorem ForestConnected.mono (h : ForestConnected rank p x u) (hpq : p ≤ q) :
    ForestConnected rank q x u :=
  Relation.ReflTransGen.mono (fun _ _ e => ⟨lt_of_lt_of_le e.1 hpq, e.2⟩) h

/-- Rejected pairs can be replaced by paths through strictly earlier pairs. -/
theorem before_iff_forestConnected :
    Before rank p x u ↔ ForestConnected rank p x u := by
  constructor
  · induction p using Nat.strong_induction_on generalizing x u with
    | h p ih =>
      unfold Before ForestConnected
      apply Relation.reflTransGen_closed
      intro i j hij
      by_cases h : Accepted rank i j
      · exact Relation.ReflTransGen.single ⟨hij, h⟩
      · have he : Before rank (rank i j) i j := Classical.byContradiction h
        have hf : ForestConnected rank (rank i j) i j := ih (rank i j) hij he
        exact hf.mono (le_of_lt hij)
  · exact Relation.ReflTransGen.mono (fun _ _ e => e.1)

/-- Thus the acceptance predicate is exactly Kruskal's test on its forest. -/
theorem accepted_iff_not_forestConnected :
    Accepted rank x y ↔ ¬ ForestConnected rank (rank x y) x y :=
  not_congr before_iff_forestConnected

theorem Accepted.ne (ha : Accepted rank x y) : x ≠ y := by
  rintro rfl
  exact ha Relation.ReflTransGen.refl

/-- For a full order the rank determines the unordered non-loop pair. -/
def DistinctRanks (rank : V → V → ℕ) : Prop :=
  ∀ {i j x y}, i ≠ j → x ≠ y → rank i j = rank x y →
    (i = x ∧ j = y) ∨ (i = y ∧ j = x)

theorem Before.refl (rank : V → V → ℕ) (p : ℕ) (i : V) : Before rank p i i :=
  Relation.ReflTransGen.refl

theorem Before.trans (h : Before rank p x y) (h' : Before rank p y u) :
    Before rank p x u :=
  Relation.ReflTransGen.trans h h'

theorem Before.tail (h : Before rank p x y) (e : rank y u < p) :
    Before rank p x u :=
  Relation.ReflTransGen.tail h e

theorem before_zero_iff : Before rank 0 x y ↔ x = y := by
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ e _ => exact False.elim (Nat.not_lt_zero _ e)
  · rintro rfl
    exact Before.refl _ _ _

theorem forestConnected_of_lt (h : rank x y < p) : ForestConnected rank p x y :=
  before_iff_forestConnected.mp (Relation.ReflTransGen.single h)

variable [PseudoMetricSpace V]

/-- The properties of an ordinal edge order used by the labels lemma.
No comparisons against the diagonal are required. -/
structure LegalOrder (rank : V → V → ℕ) : Prop where
  symm (i j : V) : rank i j = rank j i
  earlier {i j k : V} : i ≠ j → i ≠ k → dist i j < dist i k → rank i j < rank i k

theorem Before.symm (h : Before rank p x u) (ho : LegalOrder rank) : Before rank p u x := by
  have hs : Symmetric (fun i j => rank i j < p) := by
    intro i j hij
    exact (ho.symm i j) ▸ hij
  exact Relation.ReflTransGen.symmetric hs h

theorem Accepted.symm (ha : Accepted rank x y) (ho : LegalOrder rank) :
    Accepted rank y x := by
  unfold Accepted
  rw [ho.symm y x]
  exact fun h => ha (Before.symm h ho)

theorem Accepted.disjoint (ha : Accepted rank x y) (ho : LegalOrder rank)
    (hx : Before rank (rank x y) x u) : ¬ Before rank (rank x y) y u :=
  fun hy => ha (hx.trans (hy.symm ho))

/-- Updating a rank can only connect the two components of its endpoints.
This also covers a rejected edge whose endpoints are already connected. -/
theorem before_succ_iff (ho : LegalOrder rank) (hu : DistinctRanks rank) (hne : x ≠ y)
    (i j : V) :
    Before rank (rank x y + 1) i j ↔
      Before rank (rank x y) i j ∨
        ((Before rank (rank x y) i x ∨ Before rank (rank x y) i y) ∧
         (Before rank (rank x y) x j ∨ Before rank (rank x y) y j)) := by
  let p := rank x y
  have next : Before rank (p + 1) x y := Relation.ReflTransGen.single (Nat.lt_succ_self p)
  have keep {a b : V} (h : Before rank p a b) : Before rank (p + 1) a b :=
    h.mono (Nat.le_succ _)
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl (Before.refl _ _ _)
    | @tail a b _ e ih =>
      by_cases heq : a = b
      · subst b
        exact ih
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ e) with earlier | now
      · rcases ih with h | ⟨hi, ha | ha⟩
        · exact Or.inl (h.tail earlier)
        · exact Or.inr ⟨hi, Or.inl (ha.tail earlier)⟩
        · exact Or.inr ⟨hi, Or.inr (ha.tail earlier)⟩
      · have hpair := hu heq hne now
        have hi : Before rank p i x ∨ Before rank p i y := by
          rcases ih with h | h
          · rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · exact Or.inl h
            · exact Or.inr h
          · exact h.1
        right
        refine ⟨hi, ?_⟩
        rcases hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact Or.inr (Before.refl _ _ _)
        · exact Or.inl (Before.refl _ _ _)
  · rintro (h | ⟨hx | hy, hx' | hy'⟩)
    · exact keep h
    · exact keep (hx.trans hx')
    · exact ((keep hx).trans next).trans (keep hy')
    · exact ((keep hy).trans (next.symm ho)).trans (keep hx')
    · exact keep (hy.trans hy')

/-- The new component at the first endpoint is the union of the two old ones. -/
theorem component_merge (ho : LegalOrder rank) (hu : DistinctRanks rank) (hne : x ≠ y)
    (u : V) :
    Before rank (rank x y + 1) x u ↔
      Before rank (rank x y) x u ∨ Before rank (rank x y) y u := by
  rw [before_succ_iff ho hu hne]
  exact ⟨fun h => h.elim Or.inl And.right, fun h =>
    Or.inr ⟨Or.inl (Before.refl _ _ _), h⟩⟩

/-- A component meeting neither endpoint stays unchanged. -/
theorem component_unchanged (ho : LegalOrder rank) (hu : DistinctRanks rank) (hne : x ≠ y)
    {i : V} (hx : ¬ Before rank (rank x y) i x) (hy : ¬ Before rank (rank x y) i y)
    (u : V) : Before rank (rank x y + 1) i u ↔ Before rank (rank x y) i u := by
  rw [before_succ_iff ho hu hne]
  exact ⟨fun h => h.elim id (fun h' => False.elim (h'.1.elim hx hy)), Or.inl⟩

/-- Processing a rejected pair leaves every component unchanged. -/
theorem rejected_no_change (ho : LegalOrder rank) (hu : DistinctRanks rank)
    (hne : x ≠ y) (h : ¬ Accepted rank x y) (i j : V) :
    Before rank (rank x y + 1) i j ↔ Before rank (rank x y) i j := by
  have hxy : Before rank (rank x y) x y := Classical.byContradiction h
  rw [before_succ_iff ho hu hne]
  refine ⟨?_, Or.inl⟩
  rintro (h' | ⟨hx | hy, hx' | hy'⟩)
  · exact h'
  · exact hx.trans hx'
  · exact (hx.trans hxy).trans hy'
  · exact (hy.trans (hxy.symm ho)).trans hx'
  · exact hy.trans hy'

/-- The entire conclusion of the labels lemma, in a form that also
applies after decreasing the threshold or changing the source. -/
structure MergeLabels (C : V → Prop) (x : V) (g : ℝ) (b : V → ℝ) : Prop where
  nonneg (i : V) : 0 ≤ b i
  source : b x = g
  exterior (u : V) : ¬ C u → g ≤ dist x u ∧ b u = 0 ∧ ∀ i, b i ≤ dist i u
  near (i : V) : dist x i < g → dist x i ≤ b i
  propagate (i j : V) : b j < dist i j → b i ≤ dist i j

namespace MergeLabels

variable {C : V → Prop} {g s : ℝ} {b : V → ℝ}

/-- A decreasing step leaves a label at least as large as that step. -/
theorem step (h : MergeLabels C x g b) (i j : V) (hlt : dist i j < b i) :
    dist i j ≤ b j :=
  le_of_not_gt fun hj => (not_le_of_gt hlt) (h.propagate i j hj)

/-- Recenter at any vertex whose label reaches the new threshold. -/
theorem recenter (h : MergeLabels C x g b) (v : V) (hs : 0 ≤ s) (hv : s ≤ b v) :
    MergeLabels C v s (fun i => min (b i) s) := by
  refine ⟨fun i => le_min (h.nonneg i) hs, min_eq_right hv, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨_, hz, hb⟩ := h.exterior u hu
    exact ⟨hv.trans (hb v), by rw [hz, min_eq_left hs], fun i =>
      (min_le_left _ _).trans (hb i)⟩
  · intro i hi
    exact le_min (h.step v i (hi.trans_le hv)) hi.le
  · intro i j hj
    apply le_of_not_gt
    intro hi
    have hstep := h.step i j (hi.trans_le (min_le_left _ _))
    exact (not_le_of_gt hj) (le_min hstep (hi.le.trans (min_le_right _ _)))

theorem cap (h : MergeLabels C x g b) (hs : 0 ≤ s) (hsg : s ≤ g) :
    MergeLabels C x s (fun i => min (b i) s) :=
  h.recenter x hs (hsg.trans h.source.ge)

/-- The shifted source used in the large-displacement case of Appendix A. -/
theorem move (h : MergeLabels C x g b) (v : V) (hv : dist x v < g) :
    MergeLabels C v (dist x v) (fun i => min (b i) (dist x v)) :=
  h.recenter v dist_nonneg (h.near v hv)

end MergeLabels

/-- Labels at one endpoint of an accepted pair. Applying this lemma to
the reversed pair supplies the labels at the opposite endpoint.

For each vertex of the component, take the longest incident pair ranked
at or before the current pair and cap its length at the merge price. A
strictly shorter incident pair has already been processed, so its other
endpoint is in the component and has at least that much label. -/
theorem exists_mergeLabels [Fintype V] (ho : LegalOrder rank) (ha : Accepted rank x y) :
    ∃ b, MergeLabels (Before rank (rank x y) x) x (dist x y) b := by
  classical
  let C := Before rank (rank x y) x
  let score (i j : V) : ℝ :=
    if C i ∧ i ≠ j ∧ rank i j ≤ rank x y then dist i j else 0
  have ex (i : V) : ∃ k, ∀ j, score i j ≤ score i k := by
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ (score i) ⟨x, Finset.mem_univ x⟩
    exact ⟨k, fun j => hk j (Finset.mem_univ j)⟩
  let k (i : V) := Classical.choose (ex i)
  have hmax (i j : V) : score i j ≤ score i (k i) := Classical.choose_spec (ex i) j
  let b (i : V) := min (dist x y) (score i (k i))
  have hnonneg (i : V) : 0 ≤ b i := by
    refine le_min dist_nonneg ?_
    unfold score
    split
    · exact dist_nonneg
    · exact le_rfl
  have hx : b x = dist x y := by
    have hxy : score x y = dist x y :=
      if_pos ⟨Relation.ReflTransGen.refl, ha.ne, le_rfl⟩
    exact min_eq_left (hxy.ge.trans (hmax x y))
  have step (i j : V) (hij : dist i j < b i) : C j ∧ dist i j ≤ b j := by
    have hk : dist i j < score i (k i) := hij.trans_le (min_le_right _ _)
    have hgood : C i ∧ i ≠ k i ∧ rank i (k i) ≤ rank x y := by
      by_contra hbad
      have hz : score i (k i) = 0 := if_neg hbad
      exact (not_lt_of_ge dist_nonneg) (hk.trans_eq hz)
    by_cases heq : i = j
    · subst j
      exact ⟨hgood.1, hij.le⟩
    have he : score i (k i) = dist i (k i) := if_pos hgood
    have hr : rank i j < rank x y :=
      (ho.earlier heq hgood.2.1 (hk.trans_eq he)).trans_le hgood.2.2
    have hc : C j := Relation.ReflTransGen.tail hgood.1 hr
    have hji : rank j i ≤ rank x y := (ho.symm j i).le.trans hr.le
    have hscore : score j i = dist j i := if_pos ⟨hc, Ne.symm heq, hji⟩
    refine ⟨hc, le_min (hij.le.trans (min_le_left _ _)) ?_⟩
    exact (dist_comm i j).le.trans (hscore.ge.trans (hmax j i))
  refine ⟨b, hnonneg, hx, ?_, ?_, ?_⟩
  · intro u hu
    have bound (i : V) : b i ≤ dist i u :=
      le_of_not_gt fun h => hu (step i u h).1
    have hz : score u (k u) = 0 := if_neg fun h => hu h.1
    exact ⟨hx.ge.trans (bound x),
      le_antisymm ((min_le_right _ _).trans hz.le) (hnonneg u), bound⟩
  · intro i hi
    exact (step x i (hi.trans_eq hx.symm)).2
  · intro i j hj
    exact le_of_not_gt fun hi => (not_le_of_gt hj) (step i j hi).2

end OrdinalMST
