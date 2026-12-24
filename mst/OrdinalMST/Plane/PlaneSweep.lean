import OrdinalMST.Plane.PlaneLevel

/-! # A noncrossing drawing gives balanced labels on edge sides -/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical

variable {V I K : Type*} {E : Finset I} {l r : I → V} {a b : V}

def delta (v u : V) : ℝ := if u = v then 1 else 0

theorem flux_sum [Fintype V] (j : I → V → ℝ) (d : V → ℝ)
    (h : ∀ v, Flux E l r (fun i => j i v) a b (d v)) :
    (∑ i ∈ E, (j i (r i) - j i (l i))) = d b - d a := by
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun v _ => h v (delta v))
  rw [Finset.sum_comm] at H
  simpa [delta, mul_sub, Finset.sum_sub_distrib, mul_ite] using H

variable [Fintype V] (s : Sweep E l r a b)

theorem Sweep.point_flux (j : I → ℝ) (d : ℝ)
    (h : ∀ t, s.Clear t → (∑ i ∈ E, j i * (s.rightOf t (r i) - s.rightOf t (l i))) =
      d * (s.rightOf t b - s.rightOf t a)) : Flux E l r j a b d := by
  have step (v : V) : (∑ i ∈ E, j i * (delta v (r i) - delta v (l i))) =
      d * (delta v b - delta v a) := by
    obtain ⟨t,ht,ht'⟩ := separate s.x (fun i => s.x i < s.x v)
      (fun _ _ hi hj => hi.trans_le (not_lt.mp hj))
    obtain ⟨u,hu,hu'⟩ := separate s.x (fun i => s.x i ≤ s.x v)
      (fun _ _ hi hj => hi.trans_lt (not_le.mp hj))
    have ct : s.Clear t := fun i => (lt_or_ge (s.x i) (s.x v)).elim
      (fun h => (ht i h).ne) (fun h => (ht' i h.not_gt).ne')
    have cu : s.Clear u := fun i => (le_or_gt (s.x i) (s.x v)).elim
      (fun h => (hu i h).ne) (fun h => (hu' i h.not_ge).ne')
    have dif (i : V) : delta v i = s.rightOf t i - s.rightOf u i := by
      rcases lt_trichotomy (s.x i) (s.x v) with lt|eq|gt
      · simp [delta, Sweep.rightOf, (ht i lt).not_gt, (hu i lt.le).not_gt]
        exact fun e => lt.ne (congrArg s.x e)
      · obtain rfl := s.inj eq
        simp [delta, Sweep.rightOf, ht' i (lt_irrefl _), (hu i le_rfl).not_gt]
      · simp [delta, Sweep.rightOf, ht' i gt.not_gt, hu' i gt.not_ge]
        exact fun e => gt.ne' (congrArg s.x e)
    have sub := congrArg₂ (· - ·) (h t ct) (h u cu)
    dsimp only at sub
    rw [← Finset.sum_sub_distrib] at sub
    simp_rw [dif]
    refine Eq.trans ?_ (sub.trans ?_)
    · exact Finset.sum_congr rfl fun _ _ => by ring
    · ring
  intro q
  have out := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun i _ => congrArg (fun z => z * q i) (step i))
  simp only [Finset.sum_mul] at out
  rw [Finset.sum_comm] at out
  simpa [delta, mul_sub, sub_mul, ite_mul, mul_ite, Finset.sum_sub_distrib] using out

theorem Sweep.signed (J : I → K → ℝ) (D : K → ℝ)
    (flow : ∀ k, Flux E l r (fun i => J i k) a b (D k)) (p : (K → ℝ) → V → ℝ) :
    (∑ i ∈ E, ((p (s.level J i + J i) (r i) - p (s.level J i) (r i)) -
               (p (s.level J i + J i) (l i) - p (s.level J i) (l i)))) =
      (p D b - p 0 b) - (p D a - p 0 a) :=
  flux_sum (fun i v => p (s.level J i + J i) v - p (s.level J i) v)
    (fun v => p D v - p 0 v)
    (fun v => s.point_flux _ _ fun _ ht => s.flux_step J D flow ht (fun z => p z v))

theorem integrate_sweep {B : Finset (V × V)} {u v : V × V → V}
    (s : Sweep B u v a b) (orient : Oriented B u v)
    (J : V × V → K → ℝ) (D : K → ℝ)
    (flow : ∀ i, Flux B Prod.fst Prod.snd (fun e => J e i) a b (D i)) :
    ∃ L : V × V → K → ℝ, Balance B L (fun e => L e + J e) 0 D a b := by
  let pos := fun e : V × V => u e = e.1 ∧ v e = e.2
  let j := fun e => if pos e then J e else -J e
  have hf (k : K) : Flux B u v (fun i => j i k) a b (D k) := by
    intro q
    rw [← flow k q]
    refine Finset.sum_congr rfl fun e he => ?_
    by_cases h : pos e
    · simp only [j, if_pos h, h.1, h.2]
    · obtain ⟨hl,hr⟩ := (orient e he).resolve_left h
      simp only [j, if_neg h, hl,hr,Pi.neg_apply]
      ring
  let L := s.level j
  refine ⟨fun e => if pos e then L e else L e - J e, fun p => ?_⟩
  refine Eq.trans ?_ (s.signed j D hf p)
  refine Finset.sum_congr rfl fun e he => ?_
  change _ = ((p (L e + j e) (v e) - p (L e) (v e)) -
    (p (L e + j e) (u e) - p (L e) (u e)))
  by_cases h : pos e
  · simp only [change, if_pos h, j, h.1, h.2]
  · obtain ⟨hl,hr⟩ := (orient e he).resolve_left h
    simp only [change, if_neg h, j, hl, hr, sub_add_cancel, ← sub_eq_add_neg]
    ring

theorem faces_of_sweep {B : Finset (V × V)} {u v : V × V → V}
    (s : Sweep B u v a b) (orient : Oriented B u v) : Faces B a b :=
  integrate_sweep s orient

end OrdinalMST.Plane
end
