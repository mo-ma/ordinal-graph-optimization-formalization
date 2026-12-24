import OrdinalMST.Plane.PlaneSegments
import OrdinalMST.Plane.PlaneDrawing

/-! # A straight-line drawing of the required graph -/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical
variable {V W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

def mix (x y : W) (t : ℝ) := x + t • (y - x)

theorem mix_left (x y : W) (t : ℝ) (ht : 0 ≤ t) :
    dist x (mix x y t) = t * dist x y := by
  rw [dist_comm x (mix x y t), dist_comm x y, dist_eq_norm, dist_eq_norm,
    mix, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]

theorem mix_right (x y : W) (t : ℝ) (ht : t ≤ 1) :
    dist y (mix x y t) = (1-t) * dist x y := by
  have eq : y - mix x y t = (1-t) • (y-x) := by
    rw [mix,sub_smul,one_smul,sub_add_eq_sub_sub]
  rw [dist_eq_norm,eq,norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht),
    dist_comm x y, dist_eq_norm]

theorem mix_in (x y : W) (ne : x ≠ y) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Inside x y (mix x y t) := by
  have h := dist_pos.mpr ne
  constructor <;> simp only [mix_left x y t ht.le, mix_right x y t ht'.le]
  · exact mul_pos ht h
  · exact mul_pos (sub_pos.mpr ht') h
  · ring

/-- Each open edge avoids every other closed edge. All the graphs on
which we use this condition have no isolated vertices unless trivial. -/
structure Straight (B : Finset (V × V)) (P : V → W) : Prop where
  inj : Function.Injective P
  ne : ∀ e ∈ B, e.1 ≠ e.2
  noMeet : ∀ e ∈ B, ∀ f ∈ B, e ≠ f → ∀ t u : ℝ, 0 < t → t < 1 → 0 ≤ u → u ≤ 1 →
    mix (P e.1) (P e.2) t ≠ mix (P f.1) (P f.2) u

variable {B : Finset (V × V)} {P : V → W}

theorem straight [StrictConvexSpace ℝ W] [MetricSpace V] (P : V → W)
    (iso : ∀ i j, dist (P i) (P j) = dist i j) (hc : Clean B) : Straight B P := by
  have inj : Function.Injective P := fun i j eq => dist_eq_zero.mp (by rw [← iso i j,eq,dist_self])
  refine ⟨inj,hc.ne,?_⟩
  intro e he f hf hne t u ht ht' hu hu' eq
  have h := mix_in _ _ (inj.ne (hc.ne e he)) t ht ht'
  rw [eq] at h
  have vertex (z : V) (hz : mix (P f.1) (P f.2) u = P z) : False := by
    rw [hz] at h
    have hh := h.line
    have hl := h.left
    have hr := h.right
    simp only [iso] at hh hl hr
    rcases hc.lens e he z with h|h <;> linarith
  rcases hu.eq_or_lt with h0|h0
  · exact vertex f.1 (by simp [mix,← h0])
  rcases hu'.eq_or_lt with h1|h1
  · exact vertex f.2 (by simp [mix,h1])
  exact hne (inside_unique P iso hc he hf h (mix_in _ _ (inj.ne (hc.ne f hf)) u h0 h1))

theorem Straight.draw (st : Straight B P) (X Y : W →ₗ[ℝ] ℝ)
    (joint : ∀ p q, X p = X q → Y p = Y q → p = q)
    (inject : Function.Injective (fun v => X (P v))) :
    ∃ (l r : V × V → V) (d : Drawing B l r), Oriented B l r ∧ d.x = fun v => X (P v) := by
  let x := fun v => X (P v)
  let y := fun v => Y (P v)
  let t := fun (e : V × V) (z : ℝ) => (z - x e.1) / (x e.2 - x e.1)
  let h := fun (e : V × V) (z : ℝ) => y e.1 + t e z * (y e.2 - y e.1)
  let l := fun e : V × V => if x e.1 < x e.2 then e.1 else e.2
  let r := fun e : V × V => if x e.1 < x e.2 then e.2 else e.1
  have dif (e : V × V) (he : e ∈ B) : x e.1 ≠ x e.2 := inject.ne (st.ne e he)
  have ori : Oriented B l r := by
    intro e _
    by_cases c : x e.1 < x e.2 <;> simp [l,r,c]
  have lr (e : V × V) (he : e ∈ B) : x (l e) < x (r e) := by
    rcases (dif e he).lt_or_gt with lt|gt
    · simp [l,r,lt]
    · simpa [l,r,gt.not_gt] using gt
  have proj (e : V × V) (he : e ∈ B) (z : ℝ) :
      X (mix (P e.1) (P e.2) (t e z)) = z := by
    have ne := sub_ne_zero.mpr (dif e he).symm
    simp only [mix,map_add,map_smul,map_sub,smul_eq_mul]
    change x e.1 + ((z - x e.1) / (x e.2 - x e.1)) * (x e.2 - x e.1) = z
    rw [div_mul_cancel₀ _ ne, add_sub_cancel]
  have height (e : V × V) (z : ℝ) : Y (mix (P e.1) (P e.2) (t e z)) = h e z := by
    simp [mix,map_add,map_smul,map_sub,h,y]
  have ends (e : V × V) (he : e ∈ B) (i : V) (hi : i = e.1 ∨ i = e.2) : h e (x i) = y i := by
    rcases hi with rfl|rfl
    · simp [h,t]
    · simp [h,t,sub_ne_zero.mpr (dif e he).symm]
  have openI (e : V × V) (he : e ∈ B) (z : ℝ) (hl : x (l e) < z) (hr : z < x (r e)) :
      0 < t e z ∧ t e z < 1 := by
    have a := proj e he z
    simp only [mix,map_add,map_smul,map_sub,smul_eq_mul] at a
    change x e.1 + t e z * (x e.2 - x e.1) = z at a
    rcases ori e he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁] at hl <;> rw [h₂] at hr <;>
      constructor <;> by_contra! b <;> nlinarith
  have closedI (e : V × V) (he : e ∈ B) (z : ℝ) (hl : x (l e) ≤ z) (hr : z ≤ x (r e)) :
      0 ≤ t e z ∧ t e z ≤ 1 := by
    rcases hl.eq_or_lt with hl|hl
    · rw [← hl]
      have ne := sub_ne_zero.mpr (dif e he).symm
      simp only [t,l]
      split <;> simp [ne]
    rcases hr.eq_or_lt with hr|hr
    · rw [hr]
      have ne := sub_ne_zero.mpr (dif e he).symm
      simp only [t,r]
      split <;> simp [ne]
    exact ⟨(openI e he z hl hr).1.le,(openI e he z hl hr).2.le⟩
  have neq (i : V × V) (hi : i ∈ B) (j : V × V) (hj : j ∈ B) (hne : i ≠ j)
      (z : ℝ) (il : x (l i) < z) (ir : z < x (r i))
      (jl : x (l j) ≤ z) (jr : z ≤ x (r j)) : h i z ≠ h j z := by
    intro equal
    obtain ⟨a,b⟩ := openI i hi z il ir
    obtain ⟨c,d⟩ := closedI j hj z jl jr
    apply st.noMeet i hi j hj hne _ _ a b c d
    exact joint _ _ ((proj i hi z).trans (proj j hj z).symm)
      ((height i z).trans (equal.trans (height j z).symm))
  have cont (e : V × V) (_ : e ∈ B) : Continuous (h e) :=
    continuous_const.add (((continuous_id.sub continuous_const).div_const _).mul continuous_const)
  have left (e : V × V) (he : e ∈ B) : h e (x (l e)) = y (l e) :=
    ends e he _ ((ori e he).imp And.left And.left)
  have right (e : V × V) (he : e ∈ B) : h e (x (r e)) = y (r e) :=
    ends e he _ ((ori e he).symm.imp And.right And.right)
  exact ⟨l,r,⟨x,y,h,inject,lr,cont,left,right,neq⟩,ori,rfl⟩

end OrdinalMST.Plane
end
