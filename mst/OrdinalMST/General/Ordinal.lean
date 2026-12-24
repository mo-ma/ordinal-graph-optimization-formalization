import OrdinalMST.General.GeneralMetric
import OrdinalMST.Core.Output

/-!
# The ordinal-input guarantee

The output is defined before any metric is chosen. It uses the order of
the predecessor counts of pairs with a fixed tie break. This gives one
choice of a legal scan for all compatible metrics. The inequality for
every other legal scan is proved in GeneralMetric.
-/

noncomputable section
namespace OrdinalMST.Profile

open scoped Classical

variable {V : Type*} [Fintype V] (p : Profile V)

variable [Nonempty V]

theorem guarantee [PseudoMetricSpace V] (compatible : p.Compatible) :
    IsSpanningTree p.output ∧
    ∀ es : List (V × V), IsMST es →
      edgeCost p.output ≤ 563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V := by
  obtain ⟨noLoops, full, ordered⟩ :=
    Classical.choose_spec (enumerate_pairs p.rank p.rank_symm p.rank_distinct)
  let σ : Scan V := ⟨p.rank,compatible.legal,p.rank_distinct,p.order,noLoops,full,ordered⟩
  exact ⟨σ.spanning, fun _ mst => (σ.general_approximation mst).2⟩

/-- The quantifiers express metric distortion. The same returned tree
works simultaneously for all metrics respecting the profile. -/
theorem simultaneous :
    ∃ out : List (V × V), ∀ m : PseudoMetricSpace V,
      letI := m
      p.Compatible → IsSpanningTree out ∧
        ∀ es : List (V × V), IsMST es →
          edgeCost out ≤ 563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V := by
  refine ⟨p.output, ?_⟩
  intro m
  letI := m
  exact p.guarantee

end OrdinalMST.Profile
end
