import OrdinalMST.Core.Labels
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Prod

/-! # Legal pair orders, Kruskal output and total edge cost -/
noncomputable section
namespace OrdinalMST
open scoped Classical

variable {V : Type*} [PseudoMetricSpace V]

def edgeCost (es : List (V × V)) : ℝ := (es.map fun e => dist e.1 e.2).sum

/-- All off-diagonal pairs, oriented arbitrarily, listed in rank order. -/
structure Scan (V : Type*) [PseudoMetricSpace V] where
  rank : V → V → ℕ
  legal : LegalOrder rank
  distinct : DistinctRanks rank
  pairs : List (V × V)
  noLoops : ∀ e ∈ pairs, e.1 ≠ e.2
  full : ∀ x y : V, x ≠ y → (x,y) ∈ pairs ∨ (y,x) ∈ pairs
  ordered : pairs.Pairwise (fun e f => rank e.1 e.2 < rank f.1 f.2)

/-- The acceptance test uses only connectivity through earlier pairs.
Its equivalence to testing against the forest is proved in Labels. -/
def Scan.output (σ : Scan V) : List (V × V) :=
  σ.pairs.filter fun e => decide (Accepted σ.rank e.1 e.2)

theorem Scan.mem_output (σ : Scan V) (e : V × V) :
    e ∈ σ.output ↔ e ∈ σ.pairs ∧ ¬ ForestConnected σ.rank (σ.rank e.1 e.2) e.1 e.2 := by
  simp only [Scan.output, List.mem_filter, decide_eq_true_eq, accepted_iff_not_forestConnected]


end OrdinalMST
end
