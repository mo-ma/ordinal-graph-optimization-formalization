import OrdinalMST.Core.Spanning

/-! # Minimum spanning trees and diameter -/
noncomputable section
namespace OrdinalMST
variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

def IsMST (es : List (V × V)) : Prop :=
  IsSpanningTree es ∧ ∀ fs : List (V × V), IsSpanningTree fs → edgeCost es ≤ edgeCost fs

/-- Numerical diameter, using a maximum rather than an upper bound. -/
def diameter (V : Type*) [PseudoMetricSpace V] [Fintype V] [Nonempty V] : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty : (Finset.univ : Finset (V × V)).Nonempty)
    (fun p => dist p.1 p.2)

variable [Nonempty V]

theorem diameter_attained : ∃ r t : V, dist r t = diameter V := by
  obtain ⟨⟨r,t⟩,_,h⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset (V × V)).Nonempty)
    (fun p => dist p.1 p.2)
  exact ⟨r,t,h.symm⟩

theorem dist_le_diameter (r t : V) : dist r t ≤ diameter V :=
  Finset.le_sup' (fun p : V × V => dist p.1 p.2) (Finset.mem_univ (r,t))


end OrdinalMST
end
