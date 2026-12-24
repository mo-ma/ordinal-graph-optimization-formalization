import OrdinalMST.Core.Optimum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod

/-!
# Existence of the comparison optimum

The edge lists may encode many different orders. Instead of enumerating
orders, minimize total weight over the finite family of sets realized by
spanning trees. The ordinal output witnesses nonemptiness of this family.
-/

noncomputable section

namespace OrdinalMST

open scoped Classical

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

theorem Scan.exists_mst (σ : Scan V) : ∃ es : List (V × V), IsMST es := by
  let candidates := (Finset.univ : Finset (V × V)).powerset.filter
    (fun s => ∃ es : List (V × V), IsSpanningTree es ∧ es.toFinset = s)
  let cost (s : Finset (V × V)) := ∑ e ∈ s, dist e.1 e.2
  have member {es : List (V × V)} (h : IsSpanningTree es) : es.toFinset ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), es, h, rfl⟩
  have eq_cost {es : List (V × V)} (h : IsSpanningTree es) :
      cost es.toFinset = edgeCost es :=
    List.sum_toFinset (fun e => dist e.1 e.2) h.nodup
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image candidates cost
    ⟨σ.output.toFinset, member σ.spanning⟩
  obtain ⟨es, he, rfl⟩ := (Finset.mem_filter.mp hs).2
  refine ⟨es, he, ?_⟩
  intro fs hf
  rw [← eq_cost he, ← eq_cost hf]
  exact hmin _ (member hf)

end OrdinalMST

end
