import OrdinalMST.Core.MSTExists
import OrdinalMST.General.Runs.Local
import OrdinalMST.General.Chains.Orient
import OrdinalMST.General.Windows.ArmProfiles
import OrdinalMST.General.Runs.Endpoints

/-!
# The refined estimate, conditional on the geometric constructions

The scan and comparison graph are ordinary finite objects. Neither a
specific comparison-tree orientation nor a schedule of all merges is
an input. GeneralMetric instantiates both geometric inputs.
-/

noncomputable section
namespace OrdinalMST

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

variable [Nonempty V]

namespace Scan

/-- Only components of a single rooted comparison tree are combined
by a local rule. It need not make decisions about the rest of the scan. -/
def HasLocalRules (σ : Scan V) : Prop :=
  ∀ T : RootedTree V, Nonempty (T.LocalRules σ)

/-- The main cost inequality for any connected comparison graph,
conditional on the one-arm estimate and a local maintenance invariant. -/
theorem comparison_of_local (σ : Scan V)
    (one : Window.OneArm V) (localRules : σ.HasLocalRules)
    {es : List (V × V)} (connected : ∀ i j, EdgesReach es i j) :
    edgeCost σ.output ≤ 563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V := by
  obtain ⟨r,t,hd⟩ := diameter_attained (V := V)
  obtain ⟨T,hr,hcost⟩ := orient_connected r connected
  obtain ⟨K⟩ := localRules T
  have h := T.general_of_realized σ t one K.realizes
  rw [hr,hd] at h
  linarith only [h,hcost]

/-- The draft's main inequality at the level of row profiles and local rules.
The unconditional version is Scan.general_approximation in GeneralMetric. -/
theorem mst_of_profiles (σ : Scan V)
    (profiles : Window.HasArmProfiles V) (localRules : σ.HasLocalRules)
    {es : List (V × V)} (mst : IsMST es) :
    IsSpanningTree σ.output ∧
    edgeCost σ.output ≤ 563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V :=
  ⟨σ.spanning, σ.comparison_of_local (Window.oneArm_of_profiles profiles)
    localRules mst.1.connected⟩

end Scan

/-- Existence of an optimum does not require either geometric
hypothesis. Those hypotheses enter only in comparing the two costs. -/
theorem Scan.approximation_of_profiles (σ : Scan V)
    (profiles : Window.HasArmProfiles V) (localRules : σ.HasLocalRules) :
    ∃ es : List (V × V), IsMST es ∧ IsSpanningTree σ.output ∧
      edgeCost σ.output ≤ 563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V := by
  obtain ⟨es, h⟩ := σ.exists_mst
  exact ⟨es, h, σ.mst_of_profiles profiles localRules h⟩

end OrdinalMST
end
