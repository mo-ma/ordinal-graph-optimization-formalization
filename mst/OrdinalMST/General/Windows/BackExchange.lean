import OrdinalMST.General.Windows.ArmMeshes
import OrdinalMST.General.Windows.Slices

/-!
# The back rows use only the second surplus

Use t as column coordinate and v = u-M as row coordinate. On a strip
with F(-t) = c, the vertical slice lies between (1+3t)/2-M and z+t-M,
clipped to [0,-M-c]. A horizontal slice uses at most this strip.
-/

noncomputable section
namespace OrdinalMST.Window.Arm
open Balance
variable {V : Type*} [PseudoMetricSpace V]

def BackCompatible (A : Arm V) (z U M : ℝ) :
    {a b : ℝ} → Mesh a b → Mesh 0 (3*z-1-M) → Prop
  | a, b, .segment _, Y =>
    ∃ c, 0 ≤ a ∧ b ≤ 2*z-1 ∧ (∀ t, a < t → t < b → A.env z U (-t) = c) ∧
      (0 ≤ z-M+a ∨ z-M+b ≤ 0) ∧
      (0 ≤ 1/2-M+3/2*a ∨ 1/2-M+3/2*b ≤ 0) ∧
      (-M-c ≤ z-M+a ∨ z-M+b ≤ -M-c) ∧
      (-M-c ≤ 1/2-M+3/2*a ∨ 1/2-M+3/2*b ≤ -M-c) ∧
      Y.Cut (-M-c) ∧ Y.Cut (z-M+a) ∧ Y.Cut (1/2-M+3/2*a) ∧
      Y.Cut (z-M+b) ∧ Y.Cut (1/2-M+3/2*b)
  | _, _, .split X X', Y => BackCompatible A z U M X Y ∧ BackCompatible A z U M X' Y

namespace Back

variable {A : Arm V} {z U M a b c x v i j d : ℝ}

def prim (z M x v : ℝ) : ℝ :=
  max (z-M+x-v) 0 ^ 2 / 2 - max (1/2-M+3/2*x-v) 0 ^ 2 / 3

def ramp (z M x v : ℝ) : ℝ :=
  max (z-M+x-v) 0 - 2/3 * max (1/2-M+3/2*x-v) 0

def strip (z M t d : ℝ) : ℝ :=
  max (z-M+t-d) 0 - max (1/2-M+3/2*t-d) 0

private theorem diff (p q d : ℝ) (hp : q ≤ p) (hd : 0 ≤ d) :
    max (min d p - max 0 q) 0 =
      (max (p-0) 0 - max (q-0) 0) - (max (p-d) 0 - max (q-d) 0) := by
  rw [sub_zero, sub_zero]
  rcases le_total p 0 with h | h
  · rw [max_eq_right h, max_eq_right (hp.trans h), max_eq_right (sub_nonpos.mpr (h.trans hd)),
      max_eq_right (sub_nonpos.mpr (hp.trans (h.trans hd))),
      max_eq_right (sub_nonpos.mpr ((min_le_right _ _).trans (h.trans (le_max_left _ _))))]
    ring
  rw [max_eq_left h]
  rcases le_total p d with he | he
  · rw [min_eq_right he, max_eq_right (sub_nonpos.mpr he),
      max_eq_right (sub_nonpos.mpr (hp.trans he)), max_eq_left (sub_nonneg.mpr (max_le h hp)),
      max_comm q 0]
    ring
  rw [min_eq_left he, max_eq_left (sub_nonneg.mpr he)]
  rcases le_total q d with hq | hq
  · rw [max_eq_right (sub_nonpos.mpr hq), max_eq_left (sub_nonneg.mpr (max_le hd hq)),
      max_comm q 0]
    ring
  · rw [max_eq_left (hd.trans hq), max_eq_right (hd.trans hq),
      max_eq_left (sub_nonneg.mpr hq), max_eq_right (sub_nonpos.mpr hq)]
    ring

private theorem vertical (hx : x ≤ 2*z-1) (hd : 0 ≤ -M-c) :
    max (min (-x-c) z - max (M-x) ((1+x)/2)) 0 =
      strip z M x 0 - strip z M x (-M-c) := by
  have h₁ : min (-x-c) z = min (-M-c) (z-M+x) + (M-x) := by
    rcases le_total (-x-c) z with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : -M-c ≤ z-M+x)]
      ring
    · rw [min_eq_right h, min_eq_right (by linarith : z-M+x ≤ -M-c)]
      ring
  have h₂ : max (M-x) ((1+x)/2) = max 0 (1/2-M+3/2*x) + (M-x) := by
    rcases le_total (M-x) ((1+x)/2) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith : 0 ≤ 1/2-M+3/2*x)]
      ring
    · rw [max_eq_left h, max_eq_left (by linarith : 1/2-M+3/2*x ≤ 0)]
      ring
  rw [h₁, h₂, add_sub_add_right_eq_sub]
  exact diff _ _ _ (by linarith) hd

private theorem rise {f a b d : ℝ} (hab : a ≤ b) (k : ℝ) (h : 0 ≤ k)
    (hc : d ≤ f+k*a ∨ f+k*b ≤ d) :
    (b-a) * max (f+k*((a+b)/2)-d) 0 * k =
      max (f+k*b-d) 0 ^ 2 / 2 - max (f+k*a-d) 0 ^ 2 / 2 := by
  have hm := mul_le_mul_of_nonneg_left hab h
  rcases hc with hc | hc
  · rw [max_eq_left (by linarith : 0 ≤ f+k*((a+b)/2)-d),
      max_eq_left (by linarith : 0 ≤ f+k*b-d), max_eq_left (by linarith : 0 ≤ f+k*a-d)]
    ring
  · rw [max_eq_right (by linarith : f+k*((a+b)/2)-d ≤ 0),
      max_eq_right (by linarith : f+k*b-d ≤ 0), max_eq_right (by linarith : f+k*a-d ≤ 0)]
    ring

private theorem fall {r i j : ℝ} (hij : i ≤ j) (hc : r ≤ i ∨ j ≤ r) :
    (j-i)*max (r-(i+j)/2) 0 =
      max (r-i) 0 ^ 2 / 2 - max (r-j) 0 ^ 2 / 2 := by
  rcases hc with h | h
  · rw [max_eq_right (by linarith : r-(i+j)/2 ≤ 0),
      max_eq_right (by linarith : r-i ≤ 0), max_eq_right (by linarith : r-j ≤ 0)]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ r-(i+j)/2),
      max_eq_left (by linarith : 0 ≤ r-i), max_eq_left (by linarith : 0 ≤ r-j)]
    ring


private theorem column (hab : a ≤ b)
    (h₁ : d ≤ z-M+a ∨ z-M+b ≤ d)
    (h₂ : d ≤ 1/2-M+3/2*a ∨ 1/2-M+3/2*b ≤ d) :
    (b-a)*strip z M ((a+b)/2) d = prim z M b d - prim z M a d := by
  have hx := rise (f := z-M) (d := d) hab 1 zero_le_one (by simpa using h₁)
  simp only [one_mul, mul_one] at hx
  have hy := rise hab (3/2) (by norm_num) h₂
  unfold prim strip
  linarith only [hx, hy]

private theorem row (hij : i ≤ j) (h₁ : z-M+x ≤ i ∨ j ≤ z-M+x)
    (h₂ : 1/2-M+3/2*x ≤ i ∨ j ≤ 1/2-M+3/2*x) :
    (j-i)*ramp z M x ((i+j)/2) = prim z M x i - prim z M x j := by
  unfold ramp prim
  linarith only [fall hij h₁, fall hij h₂]

def bar (A : Arm V) (z U M x v : ℝ) : ℝ :=
  let u := M+v
  let lo := u - A.extend (A.Q z U) u
  max (x-lo) 0 - max (x-max lo ((2*u-1)/3)) 0

private theorem inc {p q : ℝ} (hab : a ≤ b) (h : p ≤ q) :
    max (b-q) 0 - max (a-q) 0 ≤ max (b-p) 0 - max (a-p) 0 := by
  rcases le_total a p with ha | ha
  · rw [max_eq_right (sub_nonpos.mpr ha), max_eq_right (sub_nonpos.mpr (ha.trans h))]
    exact sub_le_sub_right (max_le_max (sub_le_sub_left h b) le_rfl) _
  rw [max_eq_left (sub_nonneg.mpr ha), max_eq_left (sub_nonneg.mpr (ha.trans hab))]
  rcases le_total b q with hb | hb
  · rw [max_eq_right (sub_nonpos.mpr hb), max_eq_right (sub_nonpos.mpr (hab.trans hb))]
    linarith
  · rw [max_eq_left (sub_nonneg.mpr hb)]
    linarith [le_max_left (a-q) (0:ℝ)]

private theorem ramp_eq (z M x v : ℝ) :
    ramp z M x v = max (x-(M+v-z)) 0 - max (x-(2*(M+v)-1)/3) 0 := by
  unfold ramp
  rw [show z-M+x-v = x-(M+v-z) by ring]
  rcases le_total (1/2-M+3/2*x-v) 0 with h | h
  · rw [max_eq_right h, max_eq_right (show x-(2*(M+v)-1)/3 ≤ 0 by linarith)]
    ring
  · rw [max_eq_left h, max_eq_left (show 0 ≤ x-(2*(M+v)-1)/3 by linarith)]
    ring

private theorem active (A : Arm V) (U : ℝ) (hz : 0 ≤ z)
    (hv : v ≤ 3*z-1-M) (hab : a ≤ b) :
    bar A z U M b v - bar A z U M a v ≤ ramp z M b v - ramp z M a v := by
  have hq : A.extend (A.Q z U) (M+v) ≤ z := by
    unfold extend
    split
    · exact min_le_right _ _
    · exact hz
  rw [ramp_eq, ramp_eq]
  unfold bar
  dsimp only
  rcases le_total (M+v-A.extend (A.Q z U) (M+v)) ((2*(M+v)-1)/3) with h | h
  · rw [max_eq_right h]
    linarith only [inc hab (sub_le_sub_left hq (M+v))]
  · rw [max_eq_left h]
    linarith only [inc hab (show M+v-z ≤ (2*(M+v)-1)/3 by linarith)]

private theorem inactive (hab : a < b) (hb : b ≤ M) (hv : 0 ≤ v)
    (hF : ∀ t, a < t → t < b → A.env z U (-t) = c) (hc : -M-c ≤ v) :
    bar A z U M b v - bar A z U M a v = 0 := by
  have h : b ≤ M+v - A.extend (A.Q z U) (M+v) := by
    unfold extend
    split
    · unfold Q
      apply le_trans _ (sub_le_sub_left (min_le_left _ _) (M+v))
      by_contra! he
      obtain ⟨t, ht, ht'⟩ := exists_between (max_lt hab he)
      obtain ⟨ha, hh⟩ := max_lt_iff.mp ht
      have hrow : A.env z U (-t) < -(M+v) := horiz_to_env (by linarith) (by linarith)
      rw [hF t ha ht'] at hrow
      linarith
    · linarith
  unfold bar
  dsimp only
  rw [max_eq_right (sub_nonpos.mpr h),
    max_eq_right (sub_nonpos.mpr (h.trans (le_max_left _ _))),
    max_eq_right (sub_nonpos.mpr (hab.le.trans h)),
    max_eq_right (sub_nonpos.mpr ((hab.le.trans h).trans (le_max_left _ _)))]
  ring

private theorem horizontal (Y : Mesh i j) (hz : 0 ≤ z) (hi : 0 ≤ i) (hj : j ≤ 3*z-1-M)
    (hab : a < b) (hb : b ≤ M) (hF : ∀ t, a < t → t < b → A.env z U (-t) = c)
    (hc : Y.Cut (-M-c)) (h₁ : Y.Cut (z-M+a)) (h₂ : Y.Cut (1/2-M+3/2*a))
    (h₃ : Y.Cut (z-M+b)) (h₄ : Y.Cut (1/2-M+3/2*b)) :
    Y.eval (fun v => bar A z U M b v - bar A z U M a v) ≤
      (prim z M b (min i (-M-c)) - prim z M a (min i (-M-c))) -
      (prim z M b (min j (-M-c)) - prim z M a (min j (-M-c))) := by
  induction Y with
  | @segment i j hij =>
    rw [Mesh.eval]
    change -M-c ≤ i ∨ j ≤ -M-c at hc
    rcases hc with hc | hc
    · rw [min_eq_right hc, min_eq_right (hc.trans hij), sub_self,
        inactive hab hb (by linarith) hF (by linarith), mul_zero]
    · rw [min_eq_left (hij.trans hc), min_eq_left hc]
      have hx := active A U hz (show (i+j)/2 ≤ 3*z-1-M by linarith) hab.le
      linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr hij),
        row (M := M) (z := z) (x := a) hij h₁ h₂,
        row (M := M) (z := z) (x := b) hij h₃ h₄]
  | split X Y hx hy =>
    rw [Mesh.eval]
    linarith only [hx hi (Y.ordered.trans hj) hc.1 h₁.1 h₂.1 h₃.1 h₄.1,
      hy (hi.trans X.ordered) hj hc.2 h₁.2 h₂.2 h₃.2 h₄.2]

private theorem prim_top (hx : x ≤ 2*z-1) :
    prim z M x (min (3*z-1-M) (-M-c)) = prim z M x (-M-c) := by
  rcases le_total (-M-c) (3*z-1-M) with h | h
  · rw [min_eq_right h]
  rw [min_eq_left h]
  unfold prim
  rw [max_eq_right (show z-M+x-(3*z-1-M) ≤ 0 by linarith),
    max_eq_right (show 1/2-M+3/2*x-(3*z-1-M) ≤ 0 by linarith),
    max_eq_right (show z-M+x-(-M-c) ≤ 0 by linarith),
    max_eq_right (show 1/2-M+3/2*x-(-M-c) ≤ 0 by linarith)]

theorem exchange (X : Mesh a b) (Y : Mesh 0 (3*z-1-M)) (hz : 0 ≤ z)
    (hm : 2*z-1 ≤ M) (he : M = A.boundary z U)
    (cuts : BackCompatible A z U M X Y) :
    Y.eval (fun v => bar A z U M b v - bar A z U M a v) ≤
    X.eval (fun t => max (A.P z U t - max (M-t) ((1+t)/2)) 0) := by
  induction X with
  | @segment a b hab =>
    obtain ⟨c, ha, hb, hF, h₁, h₂, h₃, h₄, hc, ca, ca', cb, cb'⟩ := cuts
    rcases eq_or_lt_of_le hab with heq | h
    · subst b
      simp only [Mesh.eval, sub_self, zero_mul]
      have h0 : (fun _ : ℝ => (0:ℝ)) = fun x => 0*x + 0 := by funext; ring
      rw [h0, Y.affine]
      simp
    · have hd : 0 ≤ -M-c := by
        have hmid : A.env z U (-((a+b)/2)) ≤ -M := by
          rw [he, boundary, neg_neg]
          exact threshold_mono le_rfl (fun _ hx => hx.le.trans (by linarith))
        rw [hF _ (by linarith) (by linarith)] at hmid
        exact sub_nonneg.mpr hmid
      have hh := horizontal Y hz le_rfl le_rfl h (hb.trans hm) hF hc ca ca' cb cb'
      rw [min_eq_left hd, prim_top hb, prim_top (hab.trans hb)] at hh
      rw [Mesh.eval, P, vert, hF _ (by linarith) (by linarith),
        vertical (by linarith : (a+b)/2 ≤ 2*z-1) hd]
      linarith only [hh, column hab h₁ h₂, column hab h₃ h₄]
  | @split a b c X X' hx hy =>
    rw [Mesh.eval]
    have hs := add_le_add (hx cuts.1) (hy cuts.2)
    rw [← Y.add] at hs
    have hf : (fun v => bar A z U M b v - bar A z U M a v +
         (bar A z U M c v - bar A z U M b v)) =
        (fun v => bar A z U M c v - bar A z U M a v) := by funext; ring
    rw [hf] at hs
    exact hs

private theorem total (hz : 1/2 ≤ z) (hm : 2*z-1 ≤ M) (he : M = A.boundary z U)
    (hv : 0 < v) (ht : v < 3*z-1-M) :
    bar A z U M (2*z-1) v - bar A z U M 0 v =
      max (A.extend (A.Q z U) (M+v) - (1+(M+v))/3) 0 := by
  let u := M+v
  let q := A.extend (A.Q z U) u
  have hn : 0 ≤ u := by unfold u; linarith
  have hq : q ≤ u := by
    unfold q extend
    split
    · exact (min_le_left _ _).trans (back_stops hn (by unfold u; linarith))
    · exact hn
  have hlim : (2*u-1)/3 ≤ 2*z-1 := by unfold u; linarith
  change max (2*z-1-(u-q)) 0 - max (2*z-1-max (u-q) ((2*u-1)/3)) 0 -
    (max (0-(u-q)) 0 - max (0-max (u-q) ((2*u-1)/3)) 0) = max (q-(1+u)/3) 0
  rw [max_eq_right (show 0-(u-q) ≤ 0 by linarith),
    max_eq_right (show 0-max (u-q) ((2*u-1)/3) ≤ 0 by
      linarith [le_max_left (u-q) ((2*u-1)/3)])]
  rcases le_total (u-q) ((2*u-1)/3) with h | h
  · rw [max_eq_right h, max_eq_left (sub_nonneg.mpr (h.trans hlim)),
      max_eq_left (sub_nonneg.mpr hlim), max_eq_left (show 0 ≤ q-(1+u)/3 by linarith)]
    ring
  · rw [max_eq_left h, max_eq_right (show q-(1+u)/3 ≤ 0 by linarith)]
    ring

end Back

/-- Back rows consume at most W₂ on meshes resolving the envelope
breakpoints and the four clipped affine transitions per strip. -/
theorem back_exchange {A : Arm V} {z U M : ℝ}
    (X : Mesh 0 (2*z-1)) (Y : Mesh 0 (3*z-1-M)) (hz : 1/2 ≤ z)
    (hm : 2*z-1 ≤ M) (he : M = A.boundary z U)
    (cuts : BackCompatible A z U M X Y) :
    Y.eval (fun v => max (A.extend (A.Q z U) (M+v) - (1+(M+v))/3) 0) ≤
    X.eval (fun t => max (A.P z U t - max (M-t) ((1+t)/2)) 0) := by
  apply le_trans _ (Back.exchange X Y (by linarith) hm he cuts)
  exact Y.mono fun _ hv ht => (Back.total hz hm he hv ht).ge

end OrdinalMST.Window.Arm
end
