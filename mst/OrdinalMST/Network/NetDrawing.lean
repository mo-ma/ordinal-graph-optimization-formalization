import OrdinalMST.Plane.PlaneStraight
import OrdinalMST.Plane.PlaneAxes

/-! # A straight-line planar graph admits side labels for all circulations -/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical

variable {N K : Type*} [Fintype N] {B : Finset (N × N)}

/-- Planarity is expressed by the existence of a crossing-free straight-line
drawing. Its Euclidean edge lengths play no role in the network metric. -/
def Planar (B : Finset (N × N)) : Prop := ∃ P : N → ℝ × ℝ, Straight B P

theorem Planar.integrate (h : Planar B) (a : N) (J : N × N → K → ℝ)
    (flux : ∀ i, Flux B Prod.fst Prod.snd (fun e => J e i) a a 0) :
    ∃ L : N × N → K → ℝ, ∀ p : (K → ℝ) → N → ℝ,
      ∑ e ∈ B, change L (fun f => L f + J f) p e = 0 := by
  obtain ⟨P, st⟩ := h
  let X₀ := LinearMap.fst ℝ ℝ ℝ
  let Y := LinearMap.snd ℝ ℝ ℝ
  obtain ⟨ε,hε,mono⟩ := tilt (fun v => X₀ (P v)) (fun v => Y (P v))
  let X := X₀ + ε • Y
  have both (p q : ℝ × ℝ) (hx : X p = X q) (hy : Y p = Y q) : p = q := by
    simp only [X, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hy] at hx
    exact Prod.ext (show X₀ p = X₀ q from add_right_cancel hx) hy
  have inj : Function.Injective (fun i => X (P i)) := by
    intro i j he
    change X (P i) = X (P j) at he
    rcases lt_trichotomy (X₀ (P i)) (X₀ (P j)) with lt|eq|gt
    · exact ((mono _ _ lt).ne he).elim
    · apply st.inj
      apply both _ _ he
      simp only [X, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, eq] at he
      exact mul_left_cancel₀ hε.ne' (add_left_cancel he)
    · exact ((mono _ _ gt).ne he.symm).elim
  obtain ⟨l,r,d,ori,_⟩ := st.draw X Y both inj
  have ne : (Finset.univ : Finset N).Nonempty := ⟨a,Finset.mem_univ _⟩
  obtain ⟨i,_,start⟩ := Finset.exists_min_image Finset.univ d.x ne
  obtain ⟨j,_,finish⟩ := Finset.exists_max_image Finset.univ d.x ne
  let sw := d.sweep (a := i) (b := j) (fun v => start v (Finset.mem_univ _))
    (fun v => finish v (Finset.mem_univ _))
  obtain ⟨L,hl⟩ := integrate_sweep sw ori J 0 (fun k q => by rw [flux k q]; simp)
  exact ⟨L,fun p => by simpa using hl p⟩

end OrdinalMST.Plane
end
