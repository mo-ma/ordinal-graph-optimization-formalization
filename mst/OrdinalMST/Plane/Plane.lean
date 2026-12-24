import OrdinalMST.Plane.PlaneStraight
import OrdinalMST.Plane.PlaneAxes
import OrdinalMST.Core.Output

/-! # Ordinal Kruskal in a strictly convex normed plane

The theorem quantifies over every legal scan. A metric realization of
the sites is the only geometric input. The second statement exhibits
one output chosen using only the local comparisons.
-/

namespace OrdinalMST
open scoped Classical

variable {V W : Type*} [Fintype V] [Nonempty V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [StrictConvexSpace ℝ W]

theorem Scan.strict_plane [MetricSpace V] (σ : Scan V) {s : List (V × V)} (mst : IsMST s)
    (P : V → W) (iso : ∀ i j, dist (P i) (P j) = dist i j) (dim : Module.finrank ℝ W = 2) :
    IsSpanningTree σ.output ∧ edgeCost σ.output ≤ 3 * edgeCost s - 2 * diameter V := by
  refine ⟨σ.spanning,?_⟩
  obtain ⟨a,b,hd⟩ := diameter_attained (V := V)
  by_cases ne : a = b
  · rw [ne,dist_self] at hd
    have z (i j : V) : dist i j = 0 :=
      le_antisymm ((dist_le_diameter i j).trans_eq hd.symm) dist_nonneg
    have zero (es : List (V × V)) : edgeCost es = 0 := by
      induction es with
      | nil => simp [edgeCost]
      | cons e es ih => simp [edgeCost,z]
    simp [zero,← hd]
  have st := Plane.straight P iso (Plane.clean σ mst)
  have far (i j : V) : dist (P i) (P j) ≤ dist (P b) (P a) := by
    rw [iso,iso,dist_comm b a,hd]
    exact dist_le_diameter _ _
  obtain ⟨X,Y,joint,hx,first,last⟩ := Plane.axes dim P st.inj a b ne far
  obtain ⟨l,r,d,ori,ex⟩ := st.draw X Y joint hx
  have sweep := d.sweep (a := a) (b := b) (by rw [ex]; exact first) (by rw [ex]; exact last)
  rw [← hd]
  exact Plane.bound_of_faces σ mst.1 a b (Plane.faces_of_sweep sweep ori)

/-- One fixed output for all compatible metrics realized in this plane. -/
theorem Profile.strict_plane (p : Profile V) (dim : Module.finrank ℝ W = 2) :
    ∃ out : List (V × V), ∀ m : MetricSpace V,
      letI := m
      p.Compatible → ∀ P : V → W, (∀ i j, dist (P i) (P j) = dist i j) →
      IsSpanningTree out ∧ ∀ s : List (V × V), IsMST s →
        edgeCost out ≤ 3 * edgeCost s - 2 * diameter V := by
  refine ⟨p.output, ?_⟩
  intro m
  letI := m
  intro compatible P iso
  obtain ⟨nl,full,ordered⟩ := Classical.choose_spec
    (enumerate_pairs p.rank p.rank_symm p.rank_distinct)
  let σ : Scan V := ⟨p.rank,compatible.legal,p.rank_distinct,p.order,nl,full,ordered⟩
  exact ⟨σ.spanning,fun _ mst => (σ.strict_plane mst P iso dim).2⟩

end OrdinalMST
