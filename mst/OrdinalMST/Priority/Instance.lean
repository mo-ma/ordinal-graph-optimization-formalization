import OrdinalMST.Priority.Accounting
import OrdinalMST.Priority.Perturb
import OrdinalMST.Core.MSTExists

/-! # Strict lower-bound instances and the perturbation margin

The metric may depend on the priority. The quantification over scans
is nonvacuous, and costs refer to the same Scan.output and IsMST used
in the upper bounds.
-/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical

variable {V : Type*} [Fintype V] {p : V → V → ℕ} {r : ℝ}

def Hard (p : V → V → ℕ) (r : ℝ) : Prop :=
  ∃ m : MetricSpace V, letI := m;
    Strict V ∧ (∃ σ : Scan V, Follows p σ) ∧
      (∃ S : List (V × V), IsMST S) ∧
      ∀ (σ : Scan V), Follows p σ → ∀ S : List (V × V), IsMST S → r * edgeCost S < edgeCost σ.output

omit [Fintype V] in
theorem Hard.mono {q : ℝ} (h : Hard p r) (le : q ≤ r) : Hard p q := by
  obtain ⟨m,str,ex,opt,all⟩ := h
  letI := m
  refine ⟨m,str,ex,opt,fun σ run S mst => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right le ?_) (all σ run S mst)⟩
  exact List.sum_nonneg fun x hx => by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact dist_nonneg

/-- A strict gap can absorb any fixed linear perturbation cost. -/
theorem margin {M G : ℝ} (gap : r * M < G) (C : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ r * (M + C * δ) < G := by
  let k := max (r * C) 1
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ := (G - r*M) / (2*k)
  have hδ : 0 < δ := div_pos (sub_pos.mpr gap) (by positivity)
  refine ⟨δ,hδ,?_⟩
  have eq : δ * (2*k) = G - r*M := div_mul_cancel₀ _ (by positivity)
  linarith only [eq,gap,mul_le_mul_of_nonneg_right (show r*C ≤ k from le_max_left _ _) hδ.le]

/-- An integer table with a certified output charge and a connected
competitor yields a strict metric instance. -/
theorem hard_of_table {g : Table V} {L : ℕ} {G M C : ℝ}
    (hp : Fixed p) (hg : On g Finset.univ L) (hr : 0 ≤ r) (gap : r * M < G)
    (cost : ∀ [PseudoMetricSpace V] {δ : ℝ} (σ : Scan V), 0 < δ → Strict V →
      Realizes g p Finset.univ δ → Follows p σ →
      Charged σ Finset.univ G ∧ Budget (Finset.univ : Finset V) (M + C * δ)) :
    Hard p r := by
  obtain ⟨δ,hδ,hgap⟩ := margin gap C
  obtain ⟨m,str,real⟩ := realize hg hp hδ
  letI := m
  obtain ⟨τ,ht⟩ := exists_scan hp
  refine ⟨m,str,⟨τ,ht⟩,τ.exists_mst,?_⟩
  intro σ run S mst
  obtain ⟨out,budget⟩ := cost σ hδ str real run
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (budget.optimum mst) hr)
    (lt_of_lt_of_le hgap out.output)

end OrdinalMST.Priority
end
