import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.LinearCombination

/-! # Sweep coordinates with prescribed extremes

First use a norming functional of a diameter. Then tilt by a sufficiently
small multiple of a transverse coordinate to separate all the sites.
-/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical

variable {V W : Type*}

theorem tilt [Fintype V] (x y : V → ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i j, x i < x j → x i + ε * y i < x j + ε * y j := by
  have aux (A : Finset (V × V)) :
      ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
        ∀ e ∈ A, x e.1 < x e.2 → x e.1 + ε * y e.1 < x e.2 + ε * y e.2 := by
    induction A using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert e A _ ih =>
      obtain ⟨δ,hd,h⟩ := ih
      have step : ∃ d : ℝ, 0 < d ∧ ∀ ε : ℝ, 0 < ε → ε ≤ d →
          x e.1 < x e.2 → x e.1 + ε * y e.1 < x e.2 + ε * y e.2 := by
        by_cases hx : x e.1 < x e.2
        · rcases le_or_gt (y e.1) (y e.2) with hy|hy
          · exact ⟨1,one_pos,fun _ hp _ _ => add_lt_add_of_lt_of_le hx
              (mul_le_mul_of_nonneg_left hy hp.le)⟩
          · have den := sub_pos.mpr hy
            refine ⟨(x e.2 - x e.1) / (y e.1 - y e.2) / 2, div_pos (div_pos (sub_pos.mpr hx) den) (by norm_num), ?_⟩
            intro ε hp hε _
            have small : ε < (x e.2 - x e.1) / (y e.1 - y e.2) := by linarith
            linarith [(lt_div_iff₀ den).mp small]
        · exact ⟨1,one_pos,fun _ _ _ hh => (hx hh).elim⟩
      obtain ⟨d,hp,hh⟩ := step
      refine ⟨min d δ, lt_min hp hd, ?_⟩
      intro ε hε le f hf
      rcases Finset.mem_insert.mp hf with rfl|hm
      · exact hh ε hε (le_min_iff.mp le).1
      · exact h ε hε (le_min_iff.mp le).2 f hm
  obtain ⟨d,hd,h⟩ := aux Finset.univ
  exact ⟨d,hd,fun i j => h d hd le_rfl (i,j) (Finset.mem_univ _)⟩

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

theorem transverse [FiniteDimensional ℝ W] (dim : Module.finrank ℝ W = 2)
    (g : W →ₗ[ℝ] ℝ) (d : W) (hd : g d ≠ 0) :
    ∃ y : W →ₗ[ℝ] ℝ, ∀ p q : W, g p = g q → y p = y q → p = q := by
  let c := LinearEquiv.ofFinrankEq (R := ℝ) W (Fin 2 → ℝ)
    (dim.trans (Module.finrank_fin_fun ℝ).symm)
  let y : W →ₗ[ℝ] ℝ :=
    { toFun := fun p => c d 0 * c p 1 - c d 1 * c p 0
      map_add' := by intros; simp; ring
      map_smul' := by intros; simp; ring }
  refine ⟨y,fun p q hg hy => sub_eq_zero.mp ?_⟩
  let v := p-q
  have hz : g v = 0 := by simp [v,hg]
  have eq : c d 0 * c v 1 - c d 1 * c v 0 = 0 := by
    change y v = 0
    simp [v,hy]
  have aux (i : Fin 2) : (c d i) • v = (c v i) • d := by
    apply c.injective
    ext j
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num <;> linarith
  have zero (i : Fin 2) : c v i = 0 := by
    have ee := congrArg g (aux i)
    rw [map_smul,map_smul,hz,smul_zero,smul_eq_mul] at ee
    exact (mul_eq_zero.mp ee.symm).resolve_right hd
  apply c.injective
  rw [map_zero]
  exact funext zero

variable [StrictConvexSpace ℝ W]

theorem exposed (g : W →ₗ[ℝ] ℝ) (ng : ∀ v, g v ≤ ‖v‖)
    {d v : W} (hd : g d = ‖d‖) (hv : ‖v‖ ≤ ‖d‖) (hne : v ≠ d) : g v < g d := by
  have h := norm_combo_lt_of_ne hv le_rfl hne
    (show (0 : ℝ) < 1/2 by norm_num) (show (0 : ℝ) < 1/2 by norm_num) (by norm_num)
  have a := ng ((1/2 : ℝ) • v + (1/2 : ℝ) • d)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at a
  linarith only [a,h,hd]

theorem axes [Fintype V] [FiniteDimensional ℝ W] (dim : Module.finrank ℝ W = 2)
    (P : V → W) (inj : Function.Injective P) (a b : V) (ne : a ≠ b)
    (far : ∀ i j, dist (P i) (P j) ≤ dist (P b) (P a)) :
    ∃ X Y : W →ₗ[ℝ] ℝ, (∀ p q, X p = X q → Y p = Y q → p = q) ∧
      Function.Injective (fun i => X (P i)) ∧ (∀ i, X (P a) ≤ X (P i)) ∧
      ∀ i, X (P i) ≤ X (P b) := by
  let d := P b - P a
  have hd : d ≠ 0 := sub_ne_zero.mpr (inj.ne ne.symm)
  obtain ⟨f,nf,fd⟩ := exists_dual_vector ℝ d hd
  let g := f.toLinearMap
  have gd : g d = ‖d‖ := by simpa using fd
  have ng (v : W) : g v ≤ ‖v‖ := by
    have h := f.le_opNorm v
    rw [nf,one_mul,Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  obtain ⟨Y,joint⟩ := transverse dim g d (gd.trans_ne (norm_ne_zero_iff.mpr hd))
  obtain ⟨ε,pos,mono⟩ := tilt (fun i => g (P i)) (fun i => Y (P i))
  let X := g + ε • Y
  have both (p q : W) (h : X p = X q) (hy : Y p = Y q) : p = q := by
    apply joint p q _ hy
    simp only [X, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hy] at h
    exact add_right_cancel h
  refine ⟨X,Y,both,?_,?_,?_⟩
  · intro i j he
    change X (P i) = X (P j) at he
    rcases lt_trichotomy (g (P i)) (g (P j)) with lt|eq|gt
    · exact ((mono _ _ lt).ne he).elim
    · apply inj
      apply both _ _ he
      simp only [X, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, eq] at he
      exact mul_left_cancel₀ pos.ne' (add_left_cancel he)
    · exact ((mono _ _ gt).ne he.symm).elim
  · intro i
    by_cases h : i = a
    · exact h ▸ le_rfl
    have hv : ‖P b - P i‖ ≤ ‖d‖ := by simpa only [dist_eq_norm] using far b i
    have low := exposed g ng gd hv (fun eq => h (inj (by change P b - P i = P b - P a at eq; exact sub_right_inj.mp eq)))
    unfold d at low
    rw [map_sub,map_sub] at low
    exact (mono a i (by linarith)).le
  · intro i
    by_cases h : i = b
    · exact h ▸ le_rfl
    have hv : ‖P i - P a‖ ≤ ‖d‖ := by simpa only [dist_eq_norm] using far i a
    have high := exposed g ng gd hv (fun eq => h (inj (by change P i - P a = P b - P a at eq; exact sub_left_inj.mp eq)))
    unfold d at high
    rw [map_sub,map_sub] at high
    exact (mono i b (by linarith)).le

end OrdinalMST.Plane
end
