import OrdinalMST.General.Main
import OrdinalMST.Core.MSTExists
import OrdinalMST.General.Windows.ArmBudget
import OrdinalMST.General.Runs.Assembly

/-!
# Two geometric inputs to the general-metric MST theorem

This intermediate result separates the finite area computation from
run maintenance. GeneralMetric supplies both constructions.
-/

namespace OrdinalMST

variable {V : Type*} [PseudoMetricSpace V] [Fintype V] [Nonempty V]

/-- Mesh existence on active normalized arms and the local regrouping
of surviving comparison runs imply the draft's main inequality. -/
theorem general_approximation_of_geometry
    (meshes : ∀ m : PseudoMetricSpace V, @Window.HasActiveArmMeshes V m)
    (assembly : ∀ T : RootedTree V, Nonempty T.Assembly)
    (σ : Scan V) :
    ∃ es : List (V × V), IsMST es ∧ IsSpanningTree σ.output ∧
      edgeCost σ.output ≤ 563255 / 100000 * edgeCost es - 230649 / 100000 * diameter V := by
  have localRules : σ.HasLocalRules := by
    intro T
    obtain ⟨A⟩ := assembly T
    exact ⟨A.rules σ⟩
  obtain ⟨es,mst⟩ := σ.exists_mst
  exact ⟨es,mst,σ.spanning,σ.comparison_of_local
    (Window.oneArm_of_active_meshes meshes) localRules mst.1.connected⟩

end OrdinalMST
