import OrdinalMST.Plane.PlaneFlow

/-! # Sweeping a finite set of wires -/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical

variable {V I K : Type*}

theorem telescope (s : Finset I) (h : I → ℝ) (inj : Set.InjOn h s)
    (j : I → K → ℝ) (f : (K → ℝ) → ℝ) :
    (∑ e ∈ s, (f ((∑ d ∈ s with h d < h e, j d) + j e) -
      f (∑ d ∈ s with h d < h e, j d))) = f (∑ d ∈ s, j d) - f 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · simp [hs]
    obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s h hs
    have cut : (s.filter fun d => h d < h a) = s.erase a := by
      ext d
      rw [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun p => ⟨fun eq => ne_of_lt p.2 (congrArg h eq), p.1⟩,
        fun p => ⟨p.2, lt_of_le_of_ne (hmax d p.2) (fun eq => p.1 (inj p.2 ha eq))⟩⟩
    have rem (e : I) (he : e ∈ s.erase a) :
        (s.filter fun d => h d < h e) = ((s.erase a).filter fun d => h d < h e) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun p => ⟨⟨fun eq => (ne_of_lt (p.2.trans_le
        (hmax e (Finset.mem_erase.mp he).2))) (congrArg h eq), p.1⟩,p.2⟩,fun p => ⟨p.1.2,p.2⟩⟩
    have ih' := ih (s.erase a) (Finset.erase_ssubset ha)
      (fun _ he _ hd => inj (Finset.mem_erase.mp he).2 (Finset.mem_erase.mp hd).2)
    rw [← Finset.sum_erase_add _ _ ha, cut, Finset.sum_erase_add _ _ ha]
    have sm : (∑ e ∈ s.erase a, (f ((∑ d ∈ s with h d < h e, j d) + j e) -
      f (∑ d ∈ s with h d < h e, j d))) = f (∑ d ∈ s.erase a, j d) - f 0 := by
      refine Eq.trans ?_ ih'
      exact Finset.sum_congr rfl fun e he => by rw [rem e he]
    rw [sm]
    ring

/-- Choose a vertical line strictly separating a lower set of sites. -/
theorem separate [Fintype V] (X : V → ℝ) (U : V → Prop)
    (sep : ∀ i j, U i → ¬ U j → X i < X j) :
    ∃ t : ℝ, (∀ i, U i → X i < t) ∧ ∀ i, ¬ U i → t < X i := by
  by_cases hu : ∃ i, U i
  · obtain ⟨i,hi⟩ := hu
    obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image (Finset.univ.filter U) X
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
    have h (k : V) (hk : U k) := hmax k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)
    by_cases hv : ∃ j, ¬ U j
    · obtain ⟨j,hj⟩ := hv
      obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun k => ¬ U k) X
        ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
      obtain ⟨t,ht,ht'⟩ := exists_between
        (sep a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)
      exact ⟨t, fun k hk => (h k hk).trans_lt ht, fun k hk => ht'.trans_le
        (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))⟩
    · exact ⟨X a + 1, fun k hk => by linarith [h k hk], fun k hk => (hv ⟨k,hk⟩).elim⟩
  · by_cases hv : Nonempty V
    · obtain ⟨b,_,hmin⟩ := Finset.exists_min_image Finset.univ X Finset.univ_nonempty
      exact ⟨X b - 1, fun k hk => (hu ⟨k,hk⟩).elim, fun k _ => by linarith [hmin k (Finset.mem_univ _)]⟩
    · exact ⟨0, fun k _ => (hv ⟨k⟩).elim, fun k _ => (hv ⟨k⟩).elim⟩

structure Sweep (E : Finset I) (l r : I → V) (a b : V) where
  x : V → ℝ
  y : V → ℝ
  h : I → ℝ → ℝ
  inj : Function.Injective x
  start (i : V) : x a ≤ x i
  finish (i : V) : x i ≤ x b
  lr : ∀ e ∈ E, x (l e) < x (r e)
  disjoint : ∀ i ∈ E, ∀ j ∈ E, i ≠ j → ∀ t,
    x (l i) < t → t < x (r i) → x (l j) < t → t < x (r j) → h i t ≠ h j t
  below : I → I → Prop
  order : ∀ i ∈ E, ∀ j ∈ E, ∀ t,
    x (l i) < t → t < x (r i) → x (l j) < t → t < x (r j) →
      (below i j ↔ h j t < h i t)
  endpoint : ∀ i ∈ E, ∀ j ∈ E,
    ∀ v, (v = l j ∨ v = r j) → x (l i) < x v → x v < x (r i) →
      (below i j ↔ y v < h i (x v))

namespace Sweep
variable {E : Finset I} {l r : I → V} {a b : V} (s : Sweep E l r a b)

def active (t : ℝ) := E.filter fun i => s.x (l i) < t ∧ t < s.x (r i)
def Clear (t : ℝ) := ∀ v, s.x v ≠ t
def rightOf (t : ℝ) (v : V) : ℝ := if t < s.x v then 1 else 0

theorem across {t : ℝ} (ht : s.Clear t) {i : I} (hi : i ∈ E) :
    s.rightOf t (r i) - s.rightOf t (l i) = if i ∈ s.active t then 1 else 0 := by
  rcases lt_or_gt_of_ne (ht (l i)) with h|h
  · rcases lt_or_gt_of_ne (ht (r i)) with k|k
    · simp [rightOf, active, k.not_gt, h.not_gt]
    · simp [rightOf, active, hi, h, h.not_gt, k]
  · simp [rightOf, active, h, h.not_gt, h.trans (s.lr i hi)]

theorem cut_sum (j : I → ℝ) {d : ℝ} (hj : Flux E l r j a b d)
    {t : ℝ} (ht : s.Clear t) :
    ∑ e ∈ s.active t, j e = d * (s.rightOf t b - s.rightOf t a) := by
  rw [← hj (s.rightOf t), active, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [s.across ht hi]
  simp [active, hi, mul_ite]

end Sweep
end OrdinalMST.Plane
end
