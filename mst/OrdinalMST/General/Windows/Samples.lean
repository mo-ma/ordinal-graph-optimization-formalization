import OrdinalMST.General.Windows.Balance

/-!
# Integrating the scalar lower bounds by midpoint quadrature

On a finite partition the comparison functions for each row range are
piecewise affine. Each is a difference of at most two functions of the form
x ↦ c (u − x)₊. A partition that contains their breakpoints integrates each
of those functions exactly. For a function above a comparison function we
need only a pointwise bound on the interiors of the partition segments.

The application to the metric problem still requires compatible partitions
and the geometric comparisons between horizontal and vertical slices.
-/

noncomputable section
namespace OrdinalMST.Balance

/-- A finite partition into adjacent subintervals, with arbitrary parenthesization. -/
inductive Mesh : ℝ → ℝ → Type
  | segment {a b : ℝ} : a ≤ b → Mesh a b
  | split {a b c : ℝ} : Mesh a b → Mesh b c → Mesh a c

namespace Mesh

variable {a b c x u v m n : ℝ}

/-- The sum of midpoint values weighted by the widths of their subintervals. -/
def eval : {a b : ℝ} → Mesh a b → (ℝ → ℝ) → ℝ
  | a, b, .segment _, f => (b-a) * f ((a+b)/2)
  | _, _, .split l r, f => l.eval f + r.eval f

/-- No subinterval has u in its interior. -/
def Cut : {a b : ℝ} → Mesh a b → ℝ → Prop
  | a, b, .segment _, u => u ≤ a ∨ b ≤ u
  | _, _, .split l r, u => l.Cut u ∧ r.Cut u

theorem ordered (q : Mesh a b) : a ≤ b := by
  induction q with
  | segment h => exact h
  | split _ _ h k => exact h.trans k

theorem cut_left (q : Mesh a b) (h : u ≤ a) : q.Cut u := by
  induction q with
  | segment _ => exact Or.inl h
  | split l _ hl hr => exact ⟨hl h, hr (h.trans l.ordered)⟩

theorem cut_right (q : Mesh a b) (h : b ≤ u) : q.Cut u := by
  induction q with
  | segment _ => exact Or.inr h
  | split _ r hl hr => exact ⟨hl (r.ordered.trans h), hr h⟩

/-- Simultaneous partitions exist for all finite lists of breakpoints. -/
theorem exists_cut (ks : List ℝ) (h : a ≤ b) :
    ∃ q : Mesh a b, ∀ u ∈ ks, q.Cut u := by
  induction ks generalizing a b with
  | nil => exact ⟨segment h, by simp⟩
  | cons t ts ih =>
    rcases le_or_gt t a with hta | hta
    · obtain ⟨q, hq⟩ := ih h
      exact ⟨q, fun u hu => (List.mem_cons.mp hu).elim
        (fun he => he.symm ▸ q.cut_left hta) (hq u)⟩
    rcases le_or_gt b t with hbt | hbt
    · obtain ⟨q, hq⟩ := ih h
      exact ⟨q, fun u hu => (List.mem_cons.mp hu).elim
        (fun he => he.symm ▸ q.cut_right hbt) (hq u)⟩
    obtain ⟨l, hl⟩ := ih hta.le
    obtain ⟨r, hr⟩ := ih hbt.le
    refine ⟨split l r, ?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl | h'
    · exact ⟨l.cut_right le_rfl, r.cut_left le_rfl⟩
    · exact ⟨hl u h', hr u h'⟩

theorem add (q : Mesh a b) (f g : ℝ → ℝ) :
    q.eval (fun t => f t + g t) = q.eval f + q.eval g := by
  induction q with
  | segment h => simp only [eval, mul_add]
  | split _ _ ih jh => simp only [eval, ih, jh]; ring

/-- Exact integration of one clipped line. -/
theorem hinge (q : Mesh a b) (h : q.Cut u) :
    q.eval (fun t => max (u-t) 0) =
      (max (u-a) 0 ^ 2 - max (u-b) 0 ^ 2)/2 := by
  induction q with
  | @segment a b hab =>
    rw [eval]
    rcases h with hu | hu
    · rw [max_eq_right (show u-(a+b)/2 ≤ 0 by linarith),
        max_eq_right (show u-a ≤ 0 by linarith), max_eq_right (show u-b ≤ 0 by linarith)]
      ring
    · rw [max_eq_left (show 0 ≤ u-(a+b)/2 by linarith),
        max_eq_left (show 0 ≤ u-a by linarith), max_eq_left (show 0 ≤ u-b by linarith)]
      ring
  | split _ _ ih jh =>
    rw [eval, ih h.1, jh h.2]
    ring

private lemma comparison (q : Mesh a b) {f g k : ℝ → ℝ}
    (h : ∀ t, a < t → t < b → m*f t - n*g t ≤ k t) :
    m*q.eval f - n*q.eval g ≤ q.eval k := by
  induction q with
  | @segment a b hab =>
    simp only [eval]
    rcases eq_or_lt_of_le hab with he | ht
    · subst b; simp
    have hm := h ((a+b)/2) (by linarith) (by linarith)
    linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hm)]
  | @split a b c l r ih jh =>
    have hl := ih (fun t ht ht' => h t ht (ht'.trans_le r.ordered))
    have hr := jh (fun t ht ht' => h t (l.ordered.trans_lt ht) ht')
    simp only [eval]
    linarith only [hl, hr]

/-- A reusable comparison for two clipped affine functions. -/
theorem bound (q : Mesh 0 b) {k : ℝ → ℝ} (hu : q.Cut u) (hv : q.Cut v)
    (htu : u ≤ b) (htv : v ≤ b)
    (h : ∀ t, 0 < t → t < b → m*max (u-t) 0 - n*max (v-t) 0 ≤ k t) :
    m * max u 0 ^ 2 / 2 - n * max v 0 ^ 2 / 2 ≤ q.eval k := by
  have hh := comparison (m := m) (n := n) (f := fun t => max (u-t) 0)
    (g := fun t => max (v-t) 0) q h
  rw [q.hinge hu, q.hinge hv, sub_zero, sub_zero, max_eq_right (sub_nonpos.mpr htu),
    max_eq_right (sub_nonpos.mpr htv)] at hh
  linarith only [hh]

theorem single (q : Mesh 0 b) {k : ℝ → ℝ} (hu : q.Cut u) (htu : u ≤ b)
    (h : ∀ t, 0 < t → t < b → m*max (u-t) 0 ≤ k t) :
    m * max u 0 ^ 2 / 2 ≤ q.eval k := by
  have hh := bound (m := m) (n := 0) q hu (q.cut_left le_rfl) htu q.ordered
    (k := k) (fun t h1 h2 => by simpa using h t h1 h2)
  simpa using hh

end Mesh

variable {z U M T A ρ δ : ℝ}

/-- Minimum room available on the rows nearest zero. For M above the
saturation point, one applies this lemma with M reduced to 3z − 1. -/
theorem front_sum (q : Mesh 0 (2*z-1)) (hM : M ≤ 3*z-1)
    (ha : q.Cut (2*(M-1/2)/3)) (hb : q.Cut (M-z))
    {k : ℝ → ℝ}
    (h : ∀ t, 0 < t → t < 2*z-1 → max (min z (M-t)-(1+t)/2) 0 ≤ k t) :
    B z (M-(2*z-1)) ≤ q.eval k := by
  have hh : (3/2)*max (2*(M-1/2)/3) 0 ^ 2/2 - 1*max (M-z) 0 ^ 2/2 ≤ q.eval k := by
    apply q.bound ha hb (by linarith) (by linarith)
    intro t ht ht'
    apply le_trans _ (h t ht ht')
    rcases le_total z (M-t) with h1 | h1
    · rw [min_eq_left h1, max_eq_left (show 0 ≤ 2*(M-1/2)/3-t by linarith),
        max_eq_left (show 0 ≤ M-z-t by linarith)]
      linarith only [le_max_left (z-(1+t)/2) 0]
    · rw [min_eq_right h1, max_eq_right (show M-z-t ≤ 0 by linarith)]
      rcases le_total (2*(M-1/2)/3-t) 0 with hh | hh
      · rw [max_eq_right hh]
        linarith only [le_max_right (M-t-(1+t)/2) 0]
      · rw [max_eq_left hh]
        linarith only [le_max_left (M-t-(1+t)/2) 0]
  unfold B
  rw [show M-(2*z-1)-(3/2-2*z) = M-1/2 by ring, show M-(2*z-1)-(1-z) = M-z by ring]
  rcases le_total (M-1/2) 0 with h0 | h0
  · rw [max_eq_right h0]
    rw [max_eq_right (show 2*(M-1/2)/3 ≤ 0 by linarith)] at hh
    linarith only [hh]
  · rw [max_eq_left h0]
    rw [max_eq_left (show 0 ≤ 2*(M-1/2)/3 by linarith)] at hh
    linarith only [hh]


/-- The middle comparison changes formula at δ, c = T/2 − ρ and T/2.
All possible interior breakpoints for the two lower bounds are listed here. -/
structure MiddleCuts (q : Mesh 0 T) (ρ δ : ℝ) : Prop where
  joint : q.Cut ((T/2-ρ+δ)/2)
  kink : q.Cut δ
  switch : q.Cut (2*δ-T)

/-- Integrate the lower bounds in the two middle-row inequalities.
The variable v is the distance from U. -/
theorem middle_sum (q : Mesh 0 T) (hρ : 0 ≤ ρ) (cuts : MiddleCuts q ρ δ)
    {y : ℝ → ℝ}
    (h1 : ∀ v, 0 < v → v < T → min ((T-v)/2) (max (δ-v) 0) ≤ y v)
    (h2 : ∀ v, 0 < v → v < T → max (T/2-ρ-v-max (v-δ) 0) 0 ≤ y v) :
    J T ρ δ ≤ q.eval y := by
  have hT := q.ordered
  unfold J
  by_cases hd : δ ≤ 0
  · rw [if_pos hd]
    have hh : 2*max ((T/2-ρ+δ)/2) 0 ^ 2/2 ≤ q.eval y := by
      apply q.single cuts.joint (by linarith)
      intro v hv hv'
      apply le_trans _ (h2 v hv hv')
      rw [max_eq_left (show 0 ≤ v-δ by linarith)]
      rcases le_total ((T/2-ρ+δ)/2-v) 0 with h | h
      · rw [max_eq_right h]
        linarith only [le_max_right (T/2-ρ-v-(v-δ)) 0]
      · rw [max_eq_left h]
        linarith only [le_max_left (T/2-ρ-v-(v-δ)) 0]
    rcases le_total (T/2-ρ+δ) 0 with hc | hc
    · rw [max_eq_right hc]
      rw [max_eq_right (show (T/2-ρ+δ)/2 ≤ 0 by linarith)] at hh
      linarith only [hh]
    · rw [max_eq_left hc]
      rw [max_eq_left (show 0 ≤ (T/2-ρ+δ)/2 by linarith)] at hh
      linarith only [hh]
  rw [if_neg hd]
  have hp := (not_le.mp hd).le
  by_cases hc : δ < T/2-ρ
  · rw [if_pos hc]
    have hh : 2*max ((T/2-ρ+δ)/2) 0 ^ 2/2 - 1*max δ 0 ^ 2/2 ≤ q.eval y := by
      apply q.bound cuts.joint cuts.kink (by linarith) (by linarith)
      intro v hv hv'
      apply le_trans _ (h2 v hv hv')
      rcases le_total v δ with h | h
      · rw [max_eq_left (show 0 ≤ (T/2-ρ+δ)/2-v by linarith),
          max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
        linarith only [le_max_left (T/2-ρ-v-0) 0]
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
        rcases le_total ((T/2-ρ+δ)/2-v) 0 with ht | ht
        · rw [max_eq_right ht]
          linarith only [le_max_right (T/2-ρ-v-(v-δ)) 0]
        · rw [max_eq_left ht]
          linarith only [le_max_left (T/2-ρ-v-(v-δ)) 0]
    rw [max_eq_left (show 0 ≤ (T/2-ρ+δ)/2 by linarith), max_eq_left hp] at hh
    linarith only [hh]
  rw [if_neg hc]
  by_cases ht : δ ≤ T/2
  · rw [if_pos ht]
    have hh : 1*max δ 0 ^ 2/2 ≤ q.eval y := by
      apply q.single cuts.kink (by linarith)
      intro v hv hv'
      apply le_trans _ (h1 v hv hv')
      rw [one_mul]
      exact le_min (max_le (by linarith) (by linarith)) le_rfl
    rwa [one_mul, max_eq_left hp] at hh
  rw [if_neg ht]
  rcases le_total T δ with hs | hs
  · rw [max_eq_right (sub_nonpos.mpr hs)]
    have hh : (1/2)*max T 0 ^ 2/2 ≤ q.eval y := by
      apply q.single (q.cut_right le_rfl) le_rfl
      intro v hv hv'
      apply le_trans _ (h1 v hv hv')
      rw [max_eq_left (sub_nonneg.mpr hv'.le), max_eq_left (show 0 ≤ δ-v by linarith)]
      exact le_min (by linarith) (by linarith)
    rw [max_eq_left hT] at hh
    linarith only [hh]
  · rw [max_eq_left (sub_nonneg.mpr hs)]
    have hh : 1*max δ 0 ^ 2/2 - (1/2)*max (2*δ-T) 0 ^ 2/2 ≤ q.eval y := by
      apply q.bound cuts.kink cuts.switch hs (by linarith)
      intro v hv hv'
      apply le_trans _ (h1 v hv hv')
      apply le_min
      · rcases le_total (δ-v) 0 with h | h
        · rw [max_eq_right h]
          linarith only [hv', le_max_right (2*δ-T-v) 0]
        · rw [max_eq_left h]
          linarith only [le_max_left (2*δ-T-v) 0]
      · linarith only [le_max_right (2*δ-T-v) 0]
    rw [max_eq_left hp, max_eq_left (show 0 ≤ 2*δ-T by linarith)] at hh
    linarith only [hh]

/-- The back row envelope is piecewise linear with at most two bends. -/
structure BackCuts (q : Mesh 0 A) (ρ δ : ℝ) : Prop where
  joint : q.Cut ((A-3*ρ-3*δ)/4)
  kink : q.Cut (-ρ-δ)

/-- Integrate the back contribution in coordinates w = u − M. -/
theorem back_sum (q : Mesh 0 A) (cuts : BackCuts q ρ δ)
    {y : ℝ → ℝ} (h : ∀ w, 0 < w → w < A →
      max ((A-w)/3-max (w+ρ+δ) 0) 0 ≤ y w) :
    V A ρ δ ≤ q.eval y := by
  have hA := q.ordered
  unfold V
  rcases le_or_gt (-ρ) δ with hd | hd
  · rw [if_pos hd]
    have hh : (4/3)*max ((A-3*ρ-3*δ)/4) 0 ^ 2/2 ≤ q.eval y := by
      apply q.single cuts.joint (by linarith)
      intro w hw hw'
      apply le_trans _ (h w hw hw')
      rw [max_eq_left (show 0 ≤ w+ρ+δ by linarith)]
      rcases le_total ((A-3*ρ-3*δ)/4-w) 0 with h' | h'
      · rw [max_eq_right h']
        linarith only [le_max_right ((A-w)/3-(w+ρ+δ)) 0]
      · rw [max_eq_left h']
        linarith only [le_max_left ((A-w)/3-(w+ρ+δ)) 0]
    rcases le_total (A-3*ρ-3*δ) 0 with hx | hx
    · rw [max_eq_right hx]
      rw [max_eq_right (show (A-3*ρ-3*δ)/4 ≤ 0 by linarith)] at hh
      linarith only [hh]
    · rw [max_eq_left hx]
      rw [max_eq_left (show 0 ≤ (A-3*ρ-3*δ)/4 by linarith)] at hh
      linarith only [hh]
  rw [if_neg (not_le.mpr hd)]
  rcases le_total A (-ρ-δ) with ha | ha
  · rw [max_eq_right (show A+ρ+δ ≤ 0 by linarith)]
    have hh : (1/3)*max A 0 ^ 2/2 ≤ q.eval y := by
      apply q.single (q.cut_right le_rfl) le_rfl
      intro w hw hw'
      apply le_trans _ (h w hw hw')
      rw [max_eq_left (sub_nonneg.mpr hw'.le), max_eq_right (show w+ρ+δ ≤ 0 by linarith)]
      linarith only [le_max_left ((A-w)/3-0) 0]
    rw [max_eq_left hA] at hh
    linarith only [hh]
  · rw [max_eq_left (show 0 ≤ A+ρ+δ by linarith)]
    have hh : (4/3)*max ((A-3*ρ-3*δ)/4) 0 ^ 2/2 - 1*max (-ρ-δ) 0 ^ 2/2 ≤ q.eval y := by
      apply q.bound cuts.joint cuts.kink (by linarith) ha
      intro w hw hw'
      apply le_trans _ (h w hw hw')
      rcases le_total w (-ρ-δ) with h' | h'
      · rw [max_eq_left (show 0 ≤ (A-3*ρ-3*δ)/4-w by linarith),
          max_eq_left (sub_nonneg.mpr h'), max_eq_right (show w+ρ+δ ≤ 0 by linarith)]
        linarith only [le_max_left ((A-w)/3-0) 0]
      · rw [max_eq_right (sub_nonpos.mpr h'), max_eq_left (show 0 ≤ w+ρ+δ by linarith)]
        rcases le_total ((A-3*ρ-3*δ)/4-w) 0 with ht | ht
        · rw [max_eq_right ht]
          linarith only [le_max_right ((A-w)/3-(w+ρ+δ)) 0]
        · rw [max_eq_left ht]
          linarith only [le_max_left ((A-w)/3-(w+ρ+δ)) 0]
    rw [max_eq_left (show 0 ≤ (A-3*ρ-3*δ)/4 by linarith),
        max_eq_left (show 0 ≤ -ρ-δ by linarith)] at hh
    linarith only [hh]


/-- The majorant of the loss, with T = U − (2z−1), v = U − t. -/
theorem loss_sum (q : Mesh 0 (U-(2*z-1))) (hz : z ≤ 1)
    (hk : q.Cut (U-z)) :
    q.eval (fun v => (1+(U-v))/2 - max z (U-v)) = loss z (U-(2*z-1)) := by
  let T := U-(2*z-1)
  let f := fun v => (1+(U-v))/2 - max z (U-v)
  have hT : 0 ≤ T := q.ordered
  have he : ∀ v, 0 < v → v < T →
      (1/2)*max (T-v) 0 - 1*max (U-z-v) 0 = f v := by
    intro v _ hv
    rw [max_eq_left (sub_nonneg.mpr hv.le)]
    dsimp [f, T]
    rcases le_total z (U-v) with hh | hh
    · rw [max_eq_right hh, max_eq_left (show 0 ≤ U-z-v by linarith)]
      ring
    · rw [max_eq_left hh, max_eq_right (show U-z-v ≤ 0 by linarith)]
      ring
  have hlow := q.bound (m := 1/2) (n := 1) (q.cut_right le_rfl) hk le_rfl
    (show U-z ≤ U-(2*z-1) by linarith) (k := f) (fun v h h' => (he v h h').le)
  have hupp := q.bound (m := -1/2) (n := -1) (q.cut_right le_rfl) hk le_rfl
    (show U-z ≤ U-(2*z-1) by linarith) (k := fun v => -f v) (fun v h h' => by
      change -(1:ℝ)/2 * max (T-v) 0 - -1*max (U-z-v) 0 ≤ -f v
      linarith only [he v h h'])
  have hneg : q.eval (fun v => -f v) = -q.eval f := by
    have aux {a b : ℝ} (s : Mesh a b) : s.eval (fun v => -f v) = -s.eval f := by
      induction s with
      | segment h => simp only [Mesh.eval, mul_neg]
      | split _ _ ih jh => simp only [Mesh.eval, ih, jh]; ring
    exact aux q
  rw [hneg] at hupp
  dsimp [T] at hT
  rw [max_eq_left hT] at hlow hupp
  unfold loss
  rw [show U-(2*z-1)-(1-z) = U-z by ring]
  linarith only [hlow, hupp]

end OrdinalMST.Balance
