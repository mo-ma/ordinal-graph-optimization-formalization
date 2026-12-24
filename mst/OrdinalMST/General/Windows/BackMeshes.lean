import OrdinalMST.General.Windows.BackExchange
import OrdinalMST.General.Windows.Partitions

/-!
# Partitions for the second surplus

Partition the t axis at the reflected jumps of the envelope and the
four hinge crossings on each constant piece. The mesh in v = u-M
then needs five cuts per strip. Additional breakpoints on either axis
are permitted, in particular those required by the other row bounds.
-/

noncomputable section
namespace OrdinalMST.Window.Arm

open Balance

variable {V : Type*} [PseudoMetricSpace V] {A : Arm V} {z U M i j c : ℝ}

private theorem back_strip (X : Mesh i j) (hi : 0 ≤ i) (hj : j ≤ 2*z-1)
    (hc : ∀ t, i < t → t < j → A.env z U (-t) = c)
    (h₁ : X.Cut (M-z)) (h₂ : X.Cut (2*(M-1/2)/3))
    (h₃ : X.Cut (-c-z)) (h₄ : X.Cut (2*(-c-1/2)/3)) :
    ∃ ks : List ℝ, ∀ Y : Mesh 0 (3*z-1-M),
      (∀ t ∈ ks, Y.Cut t) → BackCompatible A z U M X Y := by
  induction X with
  | @segment a b hab =>
    refine ⟨[-M-c, z-M+a, 1/2-M+3/2*a, z-M+b, 1/2-M+3/2*b], ?_⟩
    intro Y hy
    refine ⟨c, hi, hj, hc, ?_, ?_, ?_, ?_, hy _ (by simp), hy _ (by simp),
      hy _ (by simp), hy _ (by simp), hy _ (by simp)⟩
    · change M-z ≤ a ∨ b ≤ M-z at h₁
      exact h₁.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    · change 2*(M-1/2)/3 ≤ a ∨ b ≤ 2*(M-1/2)/3 at h₂
      exact h₂.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    · change -c-z ≤ a ∨ b ≤ -c-z at h₃
      exact h₃.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
    · change 2*(-c-1/2)/3 ≤ a ∨ b ≤ 2*(-c-1/2)/3 at h₄
      exact h₄.imp (fun h => by linarith only [h]) (fun h => by linarith only [h])
  | split L R hl hr =>
    obtain ⟨ks, hk⟩ := hl hi (R.ordered.trans hj)
      (fun t h h' => hc t h (h'.trans_le R.ordered)) h₁.1 h₂.1 h₃.1 h₄.1
    obtain ⟨js, hj'⟩ := hr (hi.trans L.ordered) hj
      (fun t h h' => hc t (L.ordered.trans_lt h) h') h₁.2 h₂.2 h₃.2 h₄.2
    refine ⟨ks ++ js, fun Y hy => ⟨hk Y ?_, hj' Y ?_⟩⟩
    · exact fun t ht => hy t (List.mem_append.mpr (.inl ht))
    · exact fun t ht => hy t (List.mem_append.mpr (.inr ht))

/-- Preserve the original cuts while resolving the four affine
transitions on each open strip. -/
theorem refine_back (U M : ℝ) (X : Mesh i j) (hi : 0 ≤ i) (hj : j ≤ 2*z-1)
    (ho : A.o ≤ -(2*z-1)) (cuts : ∀ t ∈ A.breaks, X.Cut (-t)) :
    ∃ (X' : Mesh i j) (ks : List ℝ), (∀ t, X.Cut t → X'.Cut t) ∧
      ∀ Y : Mesh 0 (3*z-1-M), (∀ t ∈ ks, Y.Cut t) → BackCompatible A z U M X' Y := by
  induction X with
  | @segment a b hab =>
    have hstep := A.env_steps z U (Mesh.segment (neg_le_neg hab))
      (by linarith only [ho, hj]) (by linarith only [hi]) (by
        intro t ht
        have hh := cuts t ht
        change -t ≤ a ∨ b ≤ -t at hh
        change t ≤ -b ∨ -a ≤ t
        exact hh.symm.imp (fun h => by linarith only [h]) (fun h => by linarith only [h]))
    obtain ⟨c, _, _, _, hc⟩ := hstep
    have href : ∀ t, a < t → t < b → A.env z U (-t) = c :=
      fun t h h' => hc (-t) (neg_lt_neg h') (neg_lt_neg h)
    obtain ⟨X, hx⟩ := Mesh.exists_cut [M-z, 2*(M-1/2)/3, -c-z, 2*(-c-1/2)/3] hab
    obtain ⟨ks, hk⟩ := back_strip (M := M) X hi hj href (hx _ (by simp)) (hx _ (by simp))
      (hx _ (by simp)) (hx _ (by simp))
    refine ⟨X, ks, ?_, hk⟩
    intro t ht
    change t ≤ a ∨ b ≤ t at ht
    exact ht.elim X.cut_left X.cut_right
  | split L R hl hr =>
    obtain ⟨L', ks, hL, hk⟩ := hl hi (R.ordered.trans hj) (fun t ht => (cuts t ht).1)
    obtain ⟨R', js, hR, hj'⟩ := hr (hi.trans L.ordered) hj (fun t ht => (cuts t ht).2)
    refine ⟨.split L' R', ks ++ js, fun t ht => ⟨hL t ht.1, hR t ht.2⟩, ?_⟩
    intro Y hy
    exact ⟨hk Y (fun t ht => hy t (List.mem_append.mpr (.inl ht))),
      hj' Y (fun t ht => hy t (List.mem_append.mpr (.inr ht)))⟩

/-- The back contribution is at most the second surplus, with arbitrary
extra cuts prescribed on the front and back meshes. -/
theorem exists_back_mesh (A : Arm V) (z U M : ℝ) (hz : 1/2 ≤ z) (hm : 2*z-1 ≤ M)
    (hu : M ≤ 3*z-1) (he : M = A.boundary z U) (ks js : List ℝ) :
    ∃ (X : Mesh 0 (2*z-1)) (Y : Mesh 0 (3*z-1-M)),
      (∀ t ∈ ks, X.Cut t) ∧ (∀ t ∈ js, Y.Cut t) ∧
      Y.eval (fun v => max (A.extend (A.Q z U) (M+v) - (1+(M+v))/3) 0) ≤
      X.eval (fun t => max (A.P z U t - max (M-t) ((1+t)/2)) 0) := by
  have ho : A.o ≤ -(2*z-1) := by
    have hh : A.o ≤ -A.boundary z U := by
      rw [boundary, neg_neg]
      exact le_csSup (A.positions_bdd _ _ _) (Or.inl rfl)
    linarith only [hm, he, hh]
  obtain ⟨X, hx⟩ := Mesh.exists_cut ((A.breaks.map (fun t => -t)) ++ ks)
    (show 0 ≤ 2*z-1 by linarith)
  obtain ⟨X', extra, hold, hxy⟩ := refine_back U M X le_rfl le_rfl ho
    (fun t ht => hx _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨t, ht, rfl⟩))))
  obtain ⟨Y, hy⟩ := Mesh.exists_cut (extra ++ js) (sub_nonneg.mpr hu)
  have hc := hxy Y (fun t ht => hy t (List.mem_append.mpr (.inl ht)))
  exact ⟨X', Y, fun t ht => hold _ (hx _ (List.mem_append.mpr (.inr ht))),
    fun t ht => hy t (List.mem_append.mpr (.inr ht)), back_exchange X' Y hz hm he hc⟩

end OrdinalMST.Window.Arm
end
