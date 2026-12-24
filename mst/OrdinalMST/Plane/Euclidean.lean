import OrdinalMST.Plane.Plane
import Mathlib.Analysis.InnerProductSpace.Convex

/-! # The Euclidean plane -/
namespace OrdinalMST

variable {V : Type*} [Fintype V] [Nonempty V]

theorem Scan.euclidean_plane [MetricSpace V] (σ : Scan V) {s : List (V × V)}
    (mst : IsMST s) (P : V → EuclideanSpace ℝ (Fin 2))
    (iso : ∀ i j, dist (P i) (P j) = dist i j) :
    IsSpanningTree σ.output ∧ edgeCost σ.output ≤ 3 * edgeCost s - 2 * diameter V :=
  σ.strict_plane mst P iso (by simp [finrank_euclideanSpace])

theorem Profile.euclidean_plane (p : Profile V) :
    ∃ out : List (V × V), ∀ m : MetricSpace V,
      letI := m
      p.Compatible → ∀ P : V → EuclideanSpace ℝ (Fin 2),
      (∀ i j, dist (P i) (P j) = dist i j) →
      IsSpanningTree out ∧ ∀ s : List (V × V), IsMST s →
        edgeCost out ≤ 3 * edgeCost s - 2 * diameter V :=
  p.strict_plane (W := EuclideanSpace ℝ (Fin 2)) (by simp [finrank_euclideanSpace])

end OrdinalMST
