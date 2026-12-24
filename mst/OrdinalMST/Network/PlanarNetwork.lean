import OrdinalMST.Network.NetPortal
import OrdinalMST.Network.NetContract
import OrdinalMST.Core.Output

/-! # Ordinal Kruskal in planar networks

N is the set of network vertices. The graph is represented by one
orientation of each edge in B. Network paths can traverse either way.
The drawing in Plane.Planar is independent of all numerical lengths.
V is the site set, isometrically embedded in N by P.
-/
namespace OrdinalMST
open scoped Classical
open Plane

variable {V N : Type*} [Fintype V] [Nonempty V] [Fintype N]

section
variable [MetricSpace V] [MetricSpace N] (σ : Scan V)
    {s : List (V × V)} (mst : IsMST s)
    {B : Finset (N × N)} {length : N × N → ℝ}

include mst in
theorem Scan.planar_network (plane : Planar B) (net : Shortest B length)
    (P : V → N) (iso : ∀ i j, dist (P i) (P j) = dist i j)
    (mode : Function.Surjective P ∨ StrictRows V) :
    IsSpanningTree σ.output ∧ edgeCost σ.output ≤ 3 * edgeCost s := by
  obtain ⟨reg⟩ := regions P
  let a : V := Classical.choice inferInstance
  have c := clean σ mst
  have f : Faces (edges σ s.toFinset) a a := by
    apply contract (P := P) (π := reg.pick) plane c
    intro e he
    obtain ⟨f,hf,dir⟩ := reg.portal iso net mode (c.ne e he) (c.lens e he)
    exact ⟨f,passage (reg.connected net) (c.ne e he) hf dir⟩
  exact ⟨σ.spanning,by simpa using bound_of_faces σ mst.1 a a f⟩

include mst in
/-- All network vertices are sites. Ties are allowed. -/
theorem Scan.planar_all {G : Finset (V × V)} {w : V × V → ℝ}
    (plane : Planar G) (net : Shortest G w) :
    IsSpanningTree σ.output ∧ edgeCost σ.output ≤ 3 * edgeCost s :=
  σ.planar_network mst plane net id (fun _ _ => rfl) (Or.inl Function.surjective_id)

include mst in
/-- An arbitrary site subset, with strict incident distances at the sites. -/
theorem Scan.planar_sites (plane : Planar B) (net : Shortest B length)
    (P : V → N) (iso : ∀ i j, dist (P i) (P j) = dist i j) (strict : StrictRows V) :
    IsSpanningTree σ.output ∧ edgeCost σ.output ≤ 3 * edgeCost s :=
  σ.planar_network mst plane net P iso (Or.inr strict)
end

/-- The same profile output works simultaneously for all compatible
network metrics of either kind. The network itself is not an input to
the construction of the tree. -/
theorem Profile.planar_network (p : Profile V) :
    ∃ out : List (V × V), ∀ m : MetricSpace V,
      letI := m
      p.Compatible → ∀ (H : Type*) [Fintype H] (n : MetricSpace H),
      letI := n
      ∀ (B : Finset (H × H)) (length : H × H → ℝ), Planar B → Shortest B length →
      ∀ P : V → H, (∀ i j, dist (P i) (P j) = dist i j) →
      (Function.Surjective P ∨ StrictRows V) →
      IsSpanningTree out ∧ ∀ s : List (V × V), IsMST s → edgeCost out ≤ 3 * edgeCost s := by
  refine ⟨p.output, ?_⟩
  intro m
  letI := m
  intro compatible H _ n
  letI := n
  intro B length plane net P iso mode
  obtain ⟨nl,full,ordered⟩ := Classical.choose_spec
    (enumerate_pairs p.rank p.rank_symm p.rank_distinct)
  let σ : Scan V := ⟨p.rank,compatible.legal,p.rank_distinct,p.order,nl,full,ordered⟩
  exact ⟨σ.spanning,fun _ mst => (σ.planar_network mst plane net P iso mode).2⟩

end OrdinalMST
