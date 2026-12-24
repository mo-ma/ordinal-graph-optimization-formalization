import OrdinalMST.Core.Labels
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
# One legal pair order from ordinal data

A row may order equal distances arbitrarily. Only comparability between
distinct neighbors is used. The construction ranks each pair by the
number of directed pairs reaching it through reported comparisons and
orientation changes. Strict distances force strict inclusion of these
predecessor sets. A fixed index of the unordered pair resolves all ties.
The rank is defined before choosing any metric.
-/

noncomputable section

namespace OrdinalMST

variable {V : Type*}

/-- Row i reports that j precedes k in its proximity order. -/
structure Profile (V : Type*) where
  row : V → V → V → Prop
  total : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → row i j k ∨ row i k j

namespace Profile

def Compatible (p : Profile V) [PseudoMetricSpace V] : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → p.row i j k → dist i j ≤ dist i k

/-- Both orientations of an edge are mutually reachable. Incident
comparisons are directed from the reported nearer neighbor to the farther. -/
inductive Arc (p : Profile V) : V × V → V × V → Prop where
  | flip (i j : V) : Arc p (i,j) (j,i)
  | compare {i j k : V} : i ≠ j → i ≠ k → p.row i j k → Arc p (i,j) (i,k)

def Reaches (p : Profile V) : V × V → V × V → Prop :=
  Relation.ReflTransGen p.Arc

variable {p : Profile V} {e f : V × V}

theorem Compatible.monotone [PseudoMetricSpace V] (h : p.Compatible) (path : p.Reaches e f) :
    dist e.1 e.2 ≤ dist f.1 f.2 := by
  induction path with
  | refl => exact le_rfl
  | tail _ edge ih =>
    apply ih.trans
    cases edge with
    | flip i j => exact (dist_comm i j).le
    | compare hij hik hrow => exact h _ _ _ hij hik hrow

/-- A strictly shorter incident edge reaches the longer one, with no path back. -/
theorem Compatible.strict [PseudoMetricSpace V] (h : p.Compatible) {i j k : V}
    (hij : i ≠ j) (hik : i ≠ k) (hlt : dist i j < dist i k) :
    p.Reaches (i,j) (i,k) ∧ ¬ p.Reaches (i,k) (i,j) := by
  have hjk : j ≠ k := fun e => (ne_of_lt hlt) (congrArg (dist i) e)
  have hrow := (p.total i j k hij hik hjk).resolve_right
    (fun hr => (not_le_of_gt hlt) (h i k j hik hij hr))
  exact ⟨Relation.ReflTransGen.single (.compare hij hik hrow),
    fun path => (not_le_of_gt hlt) (h.monotone path)⟩

open scoped Classical

variable [Fintype V]

def predecessors (p : Profile V) (e : V × V) : Finset (V × V) :=
  Finset.univ.filter (fun a => p.Reaches a e)

theorem mem_predecessors : e ∈ p.predecessors f ↔ p.Reaches e f := by
  simp [predecessors]

theorem Reaches.subset (h : p.Reaches e f) : p.predecessors e ⊆ p.predecessors f := by
  intro a ha
  exact mem_predecessors.mpr (Relation.ReflTransGen.trans (mem_predecessors.mp ha) h)

theorem Reaches.card_lt (h : p.Reaches e f) (hn : ¬ p.Reaches f e) :
    (p.predecessors e).card < (p.predecessors f).card := by
  apply Finset.card_lt_card
  have hf : f ∈ p.predecessors f := mem_predecessors.mpr Relation.ReflTransGen.refl
  exact ⟨h.subset, fun h' => hn (mem_predecessors.mp (h' hf))⟩

theorem predecessors_flip (p : Profile V) (i j : V) :
    p.predecessors (i,j) = p.predecessors (j,i) := by
  have h : p.Reaches (i,j) (j,i) := Relation.ReflTransGen.single (.flip i j)
  have h' : p.Reaches (j,i) (i,j) := Relation.ReflTransGen.single (.flip j i)
  exact Finset.Subset.antisymm h.subset h'.subset

private def idx (e : V × V) : ℕ := (Fintype.equivFin (V × V) e).val

private theorem idx_inj (h : idx e = idx f) : e = f :=
  (Fintype.equivFin (V × V)).injective (Fin.ext h)

private def tie (i j : V) : ℕ := min (idx (i,j)) (idx (j,i))

private theorem tie_lt (i j : V) : tie i j < Fintype.card (V × V) :=
  (min_le_left _ _).trans_lt (Fintype.equivFin (V × V) (i,j)).isLt

private theorem tie_cases (i j : V) : tie i j = idx (i,j) ∨ tie i j = idx (j,i) :=
  (le_total _ _).imp min_eq_left min_eq_right

private theorem tie_inj {i j x y : V} (h : tie i j = tie x y) :
    (i = x ∧ j = y) ∨ (i = y ∧ j = x) := by
  rcases tie_cases i j with h₁ | h₁ <;> rcases tie_cases x y with h₂ | h₂ <;>
    rw [h₁, h₂] at h
  · exact Or.inl (Prod.mk.inj (idx_inj h))
  · exact Or.inr (Prod.mk.inj (idx_inj h))
  · exact Or.inr (Prod.mk.inj (idx_inj h)).symm
  · exact Or.inl (Prod.mk.inj (idx_inj h)).symm

/-- A single rank function, independent of all metric data. -/
def rank (p : Profile V) (i j : V) : ℕ :=
  (p.predecessors (i,j)).card * Fintype.card (V × V) + tie i j

theorem rank_symm (p : Profile V) (i j : V) : p.rank i j = p.rank j i := by
  rw [rank, rank, p.predecessors_flip i j, tie, tie, min_comm]

private theorem rank_strict {i j x y : V}
    (h : (p.predecessors (i,j)).card < (p.predecessors (x,y)).card) :
    p.rank i j < p.rank x y := by
  let n := Fintype.card (V × V)
  calc
    p.rank i j < ((p.predecessors (i,j)).card + 1) * n := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left (tie_lt i j) _
    _ ≤ (p.predecessors (x,y)).card * n := Nat.mul_le_mul_right n h
    _ ≤ p.rank x y := Nat.le_add_right _ _

theorem rank_distinct (p : Profile V) : DistinctRanks p.rank := by
  intro i j x y _ _ he
  rcases lt_trichotomy (p.predecessors (i,j)).card (p.predecessors (x,y)).card with h | h | h
  · exact False.elim ((ne_of_lt (rank_strict h)) he)
  · unfold rank at he
    rw [h] at he
    exact tie_inj (Nat.add_left_cancel he)
  · exact False.elim ((ne_of_lt (rank_strict h)) he.symm)

theorem Compatible.legal [PseudoMetricSpace V] (h : p.Compatible) : LegalOrder p.rank := by
  refine ⟨p.rank_symm, ?_⟩
  intro i j k hij hik hlt
  obtain ⟨forward, back⟩ := h.strict hij hik hlt
  exact rank_strict (forward.card_lt back)

/-- A common ordering for every metric compatible with the same profile.
The existential choice comes before quantification over metrics. -/
theorem common_rank (p : Profile V) :
    ∃ rank : V → V → ℕ, (∀ x y, rank x y = rank y x) ∧ DistinctRanks rank ∧
      (∀ m : PseudoMetricSpace V, @Compatible V p m → @LegalOrder V m rank) :=
  ⟨p.rank, p.rank_symm, p.rank_distinct, fun _ h => h.legal⟩

end Profile

end OrdinalMST

end
