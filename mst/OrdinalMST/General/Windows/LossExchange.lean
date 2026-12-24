import OrdinalMST.General.Windows.ArmMeshes
import OrdinalMST.General.Windows.Slices

/-!
# Exact exchange of the clipped loss

In coordinates x and v = U − t the loss in a strip with constant envelope
c lies above max(0,U+c,U−1+2x) and below U−z+x. Integrating in either
direction gives the same two quadratic hinges. Strip endpoints telescope.
-/

noncomputable section
namespace OrdinalMST.Window.Arm

open Balance

variable {V : Type*} [PseudoMetricSpace V]

/-- Breakpoints used for the vertical loss and its corresponding horizontal
slices. These elementary conditions involve the partition endpoints only. -/
def LossCompatible (A : Arm V) (z U : ℝ) :
    {a b : ℝ} → Mesh a b → Mesh 0 (U-(2*z-1)) → Prop
  | a, b, .segment _, Y =>
    ∃ c, 0 ≤ a ∧ b ≤ 1-z ∧ (∀ x, a < x → x < b → A.env z U x = c) ∧
      (max 0 (U+c) ≤ U-z+a ∨ U-z+b ≤ max 0 (U+c)) ∧
      (max 0 (U+c) ≤ U-1+2*a ∨ U-1+2*b ≤ max 0 (U+c)) ∧
      Y.Cut (U+c) ∧ Y.Cut (U-z+a) ∧ Y.Cut (U-1+2*a) ∧
      Y.Cut (U-z+b) ∧ Y.Cut (U-1+2*b)
  | _, _, .split X X', Y => LossCompatible A z U X Y ∧ LossCompatible A z U X' Y

namespace Loss

variable {A : Arm V} {z U a b c x v i j d : ℝ}

def prim (z U x v : ℝ) : ℝ :=
  max (U-z+x-v) 0 ^ 2 / 2 - max (U-1+2*x-v) 0 ^ 2 / 4

def ramp (z U x v : ℝ) : ℝ :=
  max (U-z+x-v) 0 - max (U-1+2*x-v) 0 / 2

private theorem vertical (hx : x ≤ 1-z) :
    rowLoss z (x-c) U x =
      max (U-z+x-max 0 (U+c)) 0 - max (U-1+2*x-max 0 (U+c)) 0 := by
  have h₁ : U-z+x-max 0 (U+c) = min (x-c-z) (U+x-z) := by
    rcases le_total 0 (U+c) with h | h
    · rw [max_eq_right h, min_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, min_eq_right (by linarith)]
      ring
  unfold rowLoss
  rw [← max_min_distrib_right, ← h₁]
  have h₂ : U-1+2*x-max 0 (U+c) ≤ U-z+x-max 0 (U+c) := by linarith
  rcases le_total (U-1+2*x-max 0 (U+c)) 0 with h | h
  · rw [max_eq_right h, sub_zero, min_eq_right]
    exact max_le (by linarith) (by linarith)
  · rw [max_eq_left h, max_eq_left (h.trans h₂), min_eq_left (by linarith)]
    ring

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

private theorem column (hab : a ≤ b) (hb : b ≤ 1-z)
    (h₁ : max 0 (U+c) ≤ U-z+a ∨ U-z+b ≤ max 0 (U+c))
    (h₂ : max 0 (U+c) ≤ U-1+2*a ∨ U-1+2*b ≤ max 0 (U+c)) :
    (b-a)*rowLoss z ((a+b)/2-c) U ((a+b)/2) =
      prim z U b (max 0 (U+c)) - prim z U a (max 0 (U+c)) := by
  rw [vertical (by linarith : (a+b)/2 ≤ 1-z)]
  have ha := rise (f := U-z) (d := max 0 (U+c)) hab 1 zero_le_one (by simpa using h₁)
  simp only [one_mul, mul_one] at ha
  have hc := rise hab 2 (by norm_num) h₂
  unfold prim
  linarith only [ha, hc]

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

private theorem row (hij : i ≤ j) (h₁ : U-z+x ≤ i ∨ j ≤ U-z+x)
    (h₂ : U-1+2*x ≤ i ∨ j ≤ U-1+2*x) :
    (j-i)*ramp z U x ((i+j)/2) = prim z U x i - prim z U x j := by
  unfold ramp prim
  linarith only [fall hij h₁, fall hij h₂]

def bar (A : Arm V) (z U x v : ℝ) : ℝ :=
  let t := U-v
  let high := min (A.horiz z U (-t)-t) ((1-t)/2)
  max (x-(z-t)) 0 - max (x-max (z-t) high) 0

private theorem empty (ha : 0 ≤ a) (hab : a < b)
    (hF : ∀ x, a < x → x < b → A.env z U x = c)
    (hc : v ≤ U+c) (ht : 2*z-1 < U-v) (hz : 1/2 ≤ z) :
    bar A z U b v - bar A z U a v = 0 := by
  let t := U-v
  have h : A.horiz z U (-t)-t ≤ a := by
    by_contra! h'
    obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hab h')
    have hrow : A.env z U x < -t :=
      horiz_to_env (by unfold t; linarith) (by linarith only [(lt_min_iff.mp hx').2])
    rw [hF x hx (lt_min_iff.mp hx').1] at hrow
    unfold t at hrow
    linarith only [hc, hrow]
  let K := min (A.horiz z U (-t)-t) ((1-t)/2)
  have hk : K ≤ a := (min_le_left _ _).trans h
  change max (b-(z-t)) 0 - max (b-max (z-t) K) 0 -
    (max (a-(z-t)) 0 - max (a-max (z-t) K) 0) = 0
  rcases le_total K (z-t) with hl | hl
  · rw [max_eq_left hl]
    ring
  · rw [max_eq_right hl, max_eq_left (sub_nonneg.mpr (hl.trans (hk.trans hab.le))),
      max_eq_left (sub_nonneg.mpr (hk.trans hab.le)), max_eq_left (sub_nonneg.mpr (hl.trans hk)),
      max_eq_left (sub_nonneg.mpr hk)]
    ring

private theorem full (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1-z)
    (hF : ∀ x, a < x → x < b → A.env z U x = c)
    (hc : U+c < v) (ht : 2*z-1 < U-v) (hz : 1/2 ≤ z) (hx : x ≤ b) :
    bar A z U x v = ramp z U x v := by
  let t := U-v
  have h : b ≤ A.horiz z U (-t)-t := by
    by_contra! h'
    obtain ⟨q, hq, hq'⟩ := exists_between (max_lt hab h')
    obtain ⟨hqa, hh⟩ := max_lt_iff.mp hq
    have he : A.env z U q < -t := by rw [hF q hqa hq']; unfold t; linarith
    have hrow := env_to_horiz (by unfold t; linarith) (by linarith) he
    linarith only [hrow, hh]
  have h₁ : z-t ≤ (1-t)/2 := by unfold t; linarith
  have h₂ : max (x-max (z-t) (min (A.horiz z U (-t)-t) ((1-t)/2))) 0 =
      max (x-(1-t)/2) 0 := by
    rcases le_total ((1-t)/2) (A.horiz z U (-t)-t) with h' | h'
    · rw [min_eq_right h', max_eq_right h₁]
    · rw [min_eq_left h',
        max_eq_right (sub_nonpos.mpr (hx.trans (h.trans (le_max_right (z-t) _)))),
        max_eq_right (by linarith : x-(1-t)/2 ≤ 0)]
  change max (x-(z-t)) 0 -
    max (x-max (z-t) (min (A.horiz z U (-t)-t) ((1-t)/2))) 0 = _
  rw [h₂, show x-(z-t) = U-z+x-v by unfold t; ring, ramp]
  congr 1
  rcases le_total x ((1-t)/2) with hx' | hx'
  · rw [max_eq_right (sub_nonpos.mpr hx'), max_eq_right
      (show U-1+2*x-v ≤ 0 by unfold t at hx'; linarith)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hx'), max_eq_left
      (show 0 ≤ U-1+2*x-v by unfold t at hx'; linarith)]
    unfold t
    ring

private theorem horizontal (Y : Mesh i j) (hz : 1/2 ≤ z) (hj : j ≤ U-(2*z-1))
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1-z)
    (hF : ∀ x, a < x → x < b → A.env z U x = c)
    (hc : Y.Cut (U+c)) (h₁ : Y.Cut (U-z+a)) (h₂ : Y.Cut (U-1+2*a))
    (h₃ : Y.Cut (U-z+b)) (h₄ : Y.Cut (U-1+2*b)) :
    Y.eval (fun v => bar A z U b v - bar A z U a v) =
      (prim z U b (max i (U+c)) - prim z U a (max i (U+c))) -
      (prim z U b (max j (U+c)) - prim z U a (max j (U+c))) := by
  induction Y with
  | @segment i j hij =>
    rcases eq_or_lt_of_le hij with he | h
    · subst j
      simp [Mesh.eval]
    have ht : 2*z-1 < U-(i+j)/2 := by linarith
    rw [Mesh.eval]
    change U+c ≤ i ∨ j ≤ U+c at hc
    rcases hc with hc | hc
    · have hmc : U+c < (i+j)/2 := by linarith
      rw [max_eq_left hc, max_eq_left (hc.trans hij),
        full ha hab hb hF hmc ht hz le_rfl, full ha hab hb hF hmc ht hz hab.le]
      linarith only [row (U := U) (z := z) (x := a) hij h₁ h₂,
        row (U := U) (z := z) (x := b) hij h₃ h₄]
    · rw [max_eq_right (hij.trans hc), max_eq_right hc, sub_self,
        empty ha hab hF (by linarith) ht hz, mul_zero]
  | split X Y hx hy =>
    rw [Mesh.eval, hx (Y.ordered.trans hj) hc.1 h₁.1 h₂.1 h₃.1 h₄.1,
      hy hj hc.2 h₁.2 h₂.2 h₃.2 h₄.2]
    ring

private theorem prim_top (hx : x ≤ 1-z) :
    prim z U x (max (U-(2*z-1)) (U+c)) = 0 := by
  have h := le_max_left (U-(2*z-1)) (U+c)
  unfold prim
  rw [max_eq_right (show U-z+x-max (U-(2*z-1)) (U+c) ≤ 0 by linarith),
      max_eq_right (show U-1+2*x-max (U-(2*z-1)) (U+c) ≤ 0 by linarith)]
  ring

theorem exchange (X : Mesh a b) (Y : Mesh 0 (U-(2*z-1))) (hz : 1/2 ≤ z)
    (cuts : LossCompatible A z U X Y) :
    X.eval (fun x => rowLoss z (A.vert z U x) U x) =
    Y.eval (fun v => bar A z U b v - bar A z U a v) := by
  induction X with
  | @segment a b hab =>
    obtain ⟨c, ha, hb, hF, h₁, h₂, hc, ca, ca', cb, cb'⟩ := cuts
    rcases eq_or_lt_of_le hab with he | h
    · subst b
      simp only [Mesh.eval, sub_self, zero_mul]
      have h0 : (fun _ : ℝ => (0:ℝ)) = fun x => 0*x + 0 := by funext; ring
      rw [h0, Y.affine]
      ring
    · rw [Mesh.eval, vert, hF _ (by linarith) (by linarith), column hab hb h₁ h₂,
        horizontal Y hz le_rfl ha h hb hF hc ca ca' cb cb', prim_top hb,
        prim_top (hab.trans hb), sub_self, sub_zero]
  | split X X' hx hy =>
    rw [Mesh.eval, hx cuts.1, hy cuts.2, ← Y.add]
    apply congrArg Y.eval
    funext v
    ring

private theorem bar_total (h₁ : 2*z-1 ≤ U-v) (h₂ : U-v ≤ 1)
    (h₃ : U-v ≤ A.horiz z U (-(U-v))) :
    bar A z U (1-z) v - bar A z U 0 v =
      lost z (U-v) (A.horiz z U (-(U-v))) := by
  let t := U-v
  let h := A.horiz z U (-t)
  let k := min (h-t) ((1-t)/2)
  have ht : 2*z-1 ≤ t := h₁
  have ht' : t ≤ 1 := h₂
  have hh : t ≤ h := h₃
  have hk : 0 ≤ k := le_min (by linarith) (by linarith)
  have hu : k ≤ 1-z := (min_le_right _ _).trans (by linarith)
  have he : k = min h ((1+t)/2) - t := by
    unfold k
    rcases le_total h ((1+t)/2) with h' | h'
    · rw [min_eq_left h', min_eq_left (by linarith : h-t ≤ (1-t)/2)]
    · rw [min_eq_right h', min_eq_right (by linarith : (1-t)/2 ≤ h-t)]
      ring
  have hzm : max (z-t) k ≤ 1-z := max_le (by linarith) hu
  change max (1-z-(z-t)) 0 - max (1-z-max (z-t) k) 0 -
    (max (0-(z-t)) 0 - max (0-max (z-t) k) 0) =
    max (min h ((1+t)/2) - max z t) 0
  rw [max_eq_left (by linarith : 0 ≤ 1-z-(z-t)), max_eq_left (sub_nonneg.mpr hzm),
    max_eq_right (sub_nonpos.mpr (hk.trans (le_max_right _ _))), sub_zero]
  rcases le_total z t with hzt | hzt
  · rw [max_eq_right hzt, max_eq_right (by linarith : z-t ≤ k),
      max_eq_left (by linarith : 0 ≤ 0-(z-t)), ← he, max_eq_left hk]
    ring
  · rw [max_eq_left hzt, max_eq_right (by linarith : 0-(z-t) ≤ 0)]
    rcases le_total (z-t) k with hc | hc
    · rw [max_eq_right hc, max_eq_left (by linarith : 0 ≤ min h ((1+t)/2) - z)]
      linarith
    · rw [max_eq_left hc, max_eq_right (by linarith : min h ((1+t)/2) - z ≤ 0)]
      ring

end Loss

variable {A : Arm V} {z U : ℝ}

/-- Exact transfer of the vertical loss into the middle rows. -/
theorem loss_exchange (X : Mesh 0 (1-z)) (Y : Mesh 0 (U-(2*z-1)))
    (hz : 1/2 ≤ z) (hu : U ≤ 1)
    (reach : ∀ t, 2*z-1 < t → t < U → t ≤ A.horiz z U (-t))
    (cuts : LossCompatible A z U X Y) :
    X.eval (fun x => rowLoss z (A.vert z U x) U x) =
    Y.eval (fun v => lost z (U-v) (A.horiz z U (-(U-v)))) := by
  rw [Loss.exchange X Y hz cuts]
  have h (v : ℝ) (hv : 0 < v) (hv' : v < U-(2*z-1)) :
      Loss.bar A z U (1-z) v - Loss.bar A z U 0 v =
      lost z (U-v) (A.horiz z U (-(U-v))) :=
    Loss.bar_total (by linarith) (by linarith) (reach _ (by linarith) (by linarith))
  exact le_antisymm (Y.mono fun v hv hv' => (h v hv hv').le)
    (Y.mono fun v hv hv' => (h v hv hv').ge)

end OrdinalMST.Window.Arm
