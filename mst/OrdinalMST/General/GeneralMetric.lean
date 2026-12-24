import OrdinalMST.General.Theorem
import OrdinalMST.General.Windows.CompleteArm
import OrdinalMST.General.Runs.Regroup
import OrdinalMST.General.Runs.Singleton
import OrdinalMST.General.Runs.Fuse

/-!
# Ordinal Kruskal on an arbitrary finite pseudometric space

This is the numerical main theorem of the MST draft. No component
schedule, chain decomposition, or geometric estimates are required as
inputs. A scan lists every unordered pair once and respects all strict
incident comparisons. The comparison may be any connected edge list.
-/

noncomputable section
namespace OrdinalMST

variable {V : Type*} [Fintype V] [PseudoMetricSpace V]

namespace RootedTree

def chainKit (T : RootedTree V) : T.ChainKit :=
  let paths := fun h hh => Classical.choice (T.paths h hh)
  { good := T.Aligned paths
    first := fun _ hv => T.first_aligned paths hv
    lastOwn := fun hp => hp.last_own
    prevOut := fun hp => hp.prev_out
    firstOwn := fun hp => hp.first_own
    nonroot := fun hp => hp.nonroot
    owner := fun hp => hp.owner_of
    prev := fun hp => hp.prev_of
    last := fun hp => hp.last_of
    afterOut := fun hp => hp.after_out
    fuse := fun hp hq => hp.fuse hq
    finish := fun hp => hp.finish }

theorem realized (T : RootedTree V) (σ : Scan V) : T.Realized σ :=
  (T.chainKit.assembly.rules σ).realizes

/-- The more precise bound of Appendix A, before dropping the
contributions of the first steps and the chain chord sum. -/
theorem refined (T : RootedTree V) (σ : Scan V) (t : V) :
    edgeCost σ.output ≤ 563255 / 100000 * T.M - 21199 / 100000 * T.B -
      209450 / 100000 * dist T.root t - 155069 / 100000 * T.A :=
  T.refined_of_realized σ t (Window.oneArm V) (T.realized σ)

end RootedTree

namespace Scan

variable [Nonempty V] (σ : Scan V)

/-- Theorem for an arbitrary connected comparison graph. -/
theorem comparison {es : List (V × V)} (connected : ∀ i j, EdgesReach es i j) :
    edgeCost σ.output ≤ 563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V :=
  σ.comparison_of_local (Window.oneArm V) (fun T => ⟨T.chainKit.assembly.rules σ⟩) connected

/-- Any given minimum spanning tree may be used as the comparator. -/
theorem general_approximation {es : List (V × V)} (mst : IsMST es) :
    IsSpanningTree σ.output ∧
    edgeCost σ.output ≤ 563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V :=
  ⟨σ.spanning, σ.comparison mst.1.connected⟩

/-- Existence of a minimum spanning tree and the sharp comparison. -/
theorem exists_comparison :
    ∃ es : List (V × V), IsMST es ∧ IsSpanningTree σ.output ∧
      edgeCost σ.output ≤ 563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V :=
  general_approximation_of_geometry (fun m => @Window.active_arm_meshes V m)
    (fun T => ⟨T.chainKit.assembly⟩) σ

/-- A cost inequality avoids division even for a zero-cost optimum. -/
theorem distortion {es : List (V × V)} (mst : IsMST es) :
    edgeCost σ.output ≤ 563255 / 100000 * edgeCost es := by
  obtain ⟨r,t,hr⟩ := diameter_attained (V := V)
  have hd : 0 ≤ diameter V := hr ▸ (dist_nonneg : 0 ≤ dist r t)
  linarith only [(σ.general_approximation mst).2,hd]

end Scan
end OrdinalMST
end
