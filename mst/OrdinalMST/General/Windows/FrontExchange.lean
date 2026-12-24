import OrdinalMST.General.Windows.LossMeshes

/-!
# The front-to-positive surplus exchange

Use v = 2z − 1 − t, so that horizontal rows range from 0 to B = 2z − 1.
Over a strip with constant envelope c the transferred points satisfy
max(0,B+c,B-z+x) < v < min(B,B-1+2x). The two ramps are precisely the
ones used for the clipped loss, in the opposite order.
-/

noncomputable section
namespace OrdinalMST.Window.Arm

open Balance

variable {V : Type*} [PseudoMetricSpace V]

def FrontCompatible (A : Arm V) (z U : ℝ) :
    {a b : ℝ} → Mesh a b → Mesh 0 (2*z-1) → Prop
  | a, b, .segment _, Y =>
    ∃ c, 1-z ≤ a ∧ b ≤ 1 ∧ (∀ x, a < x → x < b → A.env z U x = c) ∧
      (max 0 (2*z-1+c) ≤ 2*z-1-z+a ∨ 2*z-1-z+b ≤ max 0 (2*z-1+c)) ∧
      (max 0 (2*z-1+c) ≤ 2*z-1-1+2*a ∨ 2*z-1-1+2*b ≤ max 0 (2*z-1+c)) ∧
      (z ≤ a ∨ b ≤ z) ∧ (1/2 ≤ a ∨ b ≤ 1/2) ∧
      Y.Cut (2*z-1+c) ∧ Y.Cut (2*z-1-z+a) ∧ Y.Cut (2*z-1-1+2*a) ∧
      Y.Cut (2*z-1-z+b) ∧ Y.Cut (2*z-1-1+2*b)
  | _, _, .split X X', Y => FrontCompatible A z U X Y ∧ FrontCompatible A z U X' Y

namespace Surplus

open Loss

variable {A : Arm V} {z U a b c x v i j B : ℝ}

private theorem vertical (hx : 1-z ≤ x) (hB : B = 2*z-1)
    (hz : 1/2 ≤ z) (hc : c ≤ 0) :
    (max (B-1+2*x-max 0 (B+c)) 0 - max (B-z+x-max 0 (B+c)) 0) -
      (max (B-1+2*x-B) 0 - max (B-z+x-B) 0) ≤ rowSurplus z (x-c) x := by
  have hd : max 0 (B+c) ≤ B := max_le (by linarith) (by linarith)
  have h12 : B-z+x ≤ B-1+2*x := by linarith
  have h0 : 0 ≤ rowSurplus z (x-c) x := le_max_right _ _
  rcases le_or_gt (B-1+2*x) (max 0 (B+c)) with he | he
  · rw [max_eq_right (sub_nonpos.mpr he), max_eq_right (sub_nonpos.mpr (h12.trans he)),
      max_eq_right (sub_nonpos.mpr (he.trans hd)), max_eq_right (sub_nonpos.mpr (h12.trans (he.trans hd)))]
    linarith only [h0]
  rcases le_or_gt B (B-z+x) with hf | hf
  · rw [max_eq_left (sub_nonneg.mpr (hd.trans (hf.trans h12))),
      max_eq_left (sub_nonneg.mpr (hd.trans hf)), max_eq_left (sub_nonneg.mpr (hf.trans h12)),
      max_eq_left (sub_nonneg.mpr hf)]
    linarith only [h0]
  rw [max_eq_left (sub_nonneg.mpr he.le), max_eq_right (sub_nonpos.mpr hf.le)]
  apply le_trans _ (le_max_left _ _)
  have hu : max 0 (B+c) + max (B-z+x-max 0 (B+c)) 0 ≥ B-z+x := by
    linarith only [le_max_left (B-z+x-max 0 (B+c)) 0]
  have hv : max 0 (B+c) + max (B-z+x-max 0 (B+c)) 0 ≥ B+c := by
    linarith only [le_max_right (B-z+x-max 0 (B+c)) 0, le_max_right 0 (B+c)]
  have hp := le_max_left (B-1+2*x-B) (0:ℝ)
  have hq := le_max_right (B-1+2*x-B) (0:ℝ)
  apply le_sub_iff_add_le.mpr
  apply le_min
  · rcases le_total x (1-x) with h | h
    · rw [max_eq_right h]; linarith only [hv, hq]
    · rw [max_eq_left h]; linarith only [hv, hp]
  · rcases le_total x (1-x) with h | h
    · rw [max_eq_right h]; linarith only [hu, hq]
    · rw [max_eq_left h]; linarith only [hu, hp]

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


private theorem column (hab : a ≤ b) (ha : 1-z ≤ a)
    (hB : B = 2*z-1) (hz : 1/2 ≤ z) (hc : c ≤ 0)
    (h₁ : max 0 (B+c) ≤ B-z+a ∨ B-z+b ≤ max 0 (B+c))
    (h₂ : max 0 (B+c) ≤ B-1+2*a ∨ B-1+2*b ≤ max 0 (B+c))
    (h₃ : z ≤ a ∨ b ≤ z) (h₄ : 1/2 ≤ a ∨ b ≤ 1/2) :
    (prim z B a (max 0 (B+c)) - prim z B b (max 0 (B+c))) -
      (prim z B a B - prim z B b B) ≤ (b-a)*rowSurplus z ((a+b)/2-c) ((a+b)/2) := by
  have hva := mul_le_mul_of_nonneg_left
    (vertical (by linarith : 1-z ≤ (a+b)/2) hB hz hc) (sub_nonneg.mpr hab)
  have h₅ : B ≤ B-z+a ∨ B-z+b ≤ B := by
    rcases h₃ with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have h₆ : B ≤ B-1+2*a ∨ B-1+2*b ≤ B := by
    rcases h₄ with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have h1 := rise (f := B-z) (d := max 0 (B+c)) hab 1 zero_le_one (by simpa using h₁)
  have h2 := rise hab 2 (by norm_num) h₂
  have h3 := rise (f := B-z) (d := B) hab 1 zero_le_one (by simpa using h₅)
  have h4 := rise hab 2 (by norm_num) h₆
  simp only [one_mul, mul_one] at h1 h3
  unfold prim
  linarith only [h1,h2,h3,h4,hva]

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


def top (A : Arm V) (z U x v : ℝ) : ℝ :=
  let t := 2*z-1-v
  let high := min (A.horiz z U (-t)-t) (z-t)
  max (x-(1-t)/2) 0 - max (x-max ((1-t)/2) high) 0

private theorem empty (ha : 1-z ≤ a) (hab : a < b)
    (hF : ∀ x, a < x → x < b → A.env z U x = c)
    (hc : v ≤ 2*z-1+c) (ht : 0 < 2*z-1-v) (hz : z ≤ 1) :
    top A z U b v - top A z U a v = 0 := by
  let t := 2*z-1-v
  have h : A.horiz z U (-t)-t ≤ a := by
    by_contra! h'
    obtain ⟨x, hx, hx'⟩ := exists_between (lt_min hab h')
    have hrow : A.env z U x < -t :=
      horiz_to_env (by unfold t; linarith) (by linarith only [(lt_min_iff.mp hx').2])
    rw [hF x hx (lt_min_iff.mp hx').1] at hrow
    unfold t at hrow
    linarith only [hc, hrow]
  let K := min (A.horiz z U (-t)-t) (z-t)
  have hk : K ≤ a := (min_le_left _ _).trans h
  change max (b-(1-t)/2) 0 - max (b-max ((1-t)/2) K) 0 -
    (max (a-(1-t)/2) 0 - max (a-max ((1-t)/2) K) 0) = 0
  rcases le_total K ((1-t)/2) with hl | hl
  · rw [max_eq_left hl]
    ring
  · rw [max_eq_right hl, max_eq_left (sub_nonneg.mpr (hl.trans (hk.trans hab.le))),
      max_eq_left (sub_nonneg.mpr (hk.trans hab.le)), max_eq_left (sub_nonneg.mpr (hl.trans hk)),
      max_eq_left (sub_nonneg.mpr hk)]
    ring

private theorem full (ha : 1-z ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hF : ∀ x, a < x → x < b → A.env z U x = c)
    (hc : 2*z-1+c < v) (ht : 0 < 2*z-1-v) (hv : 0 ≤ v)
    (hz : z ≤ 1) (hx : x ≤ b) :
    top A z U x v = -ramp z (2*z-1) x v := by
  let t := 2*z-1-v
  have h : b ≤ A.horiz z U (-t)-t := by
    by_contra! h'
    obtain ⟨q, hq, hq'⟩ := exists_between (max_lt hab h')
    obtain ⟨hqa, hh⟩ := max_lt_iff.mp hq
    have he : A.env z U q < -t := by rw [hF q hqa hq']; unfold t; linarith
    have hrow := env_to_horiz (by unfold t; linarith) (by linarith) he
    linarith only [hrow, hh]
  have h₁ : (1-t)/2 ≤ z-t := by unfold t; linarith
  have h₂ : max (x-max ((1-t)/2) (min (A.horiz z U (-t)-t) (z-t))) 0 =
      max (x-(z-t)) 0 := by
    rcases le_total (z-t) (A.horiz z U (-t)-t) with h' | h'
    · rw [min_eq_right h', max_eq_right h₁]
    · rw [min_eq_left h',
        max_eq_right (sub_nonpos.mpr (hx.trans (h.trans (le_max_right ((1-t)/2) _)))),
        max_eq_right (by linarith : x-(z-t) ≤ 0)]
  change max (x-(1-t)/2) 0 -
    max (x-max ((1-t)/2) (min (A.horiz z U (-t)-t) (z-t))) 0 = _
  rw [h₂, show x-(z-t) = 2*z-1-z+x-v by unfold t; ring, ramp, neg_sub]
  congr 1
  rcases le_total x ((1-t)/2) with hx' | hx'
  · rw [max_eq_right (sub_nonpos.mpr hx'), max_eq_right
      (show 2*z-1-1+2*x-v ≤ 0 by unfold t at hx'; linarith)]
    ring
  · rw [max_eq_left (sub_nonneg.mpr hx'), max_eq_left
      (show 0 ≤ 2*z-1-1+2*x-v by unfold t at hx'; linarith)]
    unfold t
    ring

private theorem horizontal (Y : Mesh i j) (hz : z ≤ 1) (hi : 0 ≤ i) (hj : j ≤ 2*z-1)
    (ha : 1-z ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hF : ∀ x, a < x → x < b → A.env z U x = c)
    (hc : Y.Cut (2*z-1+c)) (h₁ : Y.Cut (2*z-1-z+a)) (h₂ : Y.Cut (2*z-1-1+2*a))
    (h₃ : Y.Cut (2*z-1-z+b)) (h₄ : Y.Cut (2*z-1-1+2*b)) :
    Y.eval (fun v => top A z U b v - top A z U a v) =
      (prim z (2*z-1) a (max i (2*z-1+c)) - prim z (2*z-1) b (max i (2*z-1+c))) -
      (prim z (2*z-1) a (max j (2*z-1+c)) - prim z (2*z-1) b (max j (2*z-1+c))) := by
  induction Y with
  | @segment i j hij =>
    rcases eq_or_lt_of_le hij with he | h
    · subst j
      simp [Mesh.eval]
    have ht : 0 < 2*z-1-(i+j)/2 := by linarith
    have hv : 0 ≤ (i+j)/2 := by linarith
    rw [Mesh.eval]
    change 2*z-1+c ≤ i ∨ j ≤ 2*z-1+c at hc
    rcases hc with hc | hc
    · have hmc : 2*z-1+c < (i+j)/2 := by linarith
      rw [max_eq_left hc, max_eq_left (hc.trans hij),
        full ha hab hb hF hmc ht hv hz le_rfl, full ha hab hb hF hmc ht hv hz hab.le]
      linarith only [row (U := 2*z-1) (z := z) (x := a) hij h₁ h₂,
        row (U := 2*z-1) (z := z) (x := b) hij h₃ h₄]
    · rw [max_eq_right (hij.trans hc), max_eq_right hc, sub_self,
        empty ha hab hF (by linarith) ht hz, mul_zero]
  | split X Y hx hy =>
    rw [Mesh.eval, hx hi (Y.ordered.trans hj) hc.1 h₁.1 h₂.1 h₃.1 h₄.1,
      hy (hi.trans X.ordered) hj hc.2 h₁.2 h₂.2 h₃.2 h₄.2]
    ring

theorem exchange (X : Mesh a b) (Y : Mesh 0 (2*z-1)) (hz : 1/2 ≤ z) (hz' : z ≤ 1)
    (cuts : FrontCompatible A z U X Y) :
    Y.eval (fun v => top A z U b v - top A z U a v) ≤
    X.eval (fun x => rowSurplus z (A.vert z U x) x) := by
  induction X with
  | @segment a b hab =>
    obtain ⟨c, ha, hb, hF, h₁, h₂, h₃, h₄, hc, ca, ca', cb, cb'⟩ := cuts
    rcases eq_or_lt_of_le hab with he | h
    · subst b
      simp only [Mesh.eval, sub_self, zero_mul]
      have h0 : (fun _ : ℝ => (0:ℝ)) = fun x => 0*x + 0 := by funext; ring
      rw [h0, Y.affine]
      simp
    · have hmid := hF ((a+b)/2) (by linarith) (by linarith)
      have hcz : c ≤ 0 := hmid.ge.trans (A.env_le_zero z U (by linarith))
      rw [Mesh.eval, vert, hmid, horizontal Y hz' le_rfl le_rfl ha h hb hF hc ca ca' cb cb',
        max_eq_left (by linarith : 2*z-1+c ≤ 2*z-1)]
      exact column hab ha rfl hz hcz h₁ h₂ h₃ h₄
  | split X X' hx hy =>
    rw [Mesh.eval]
    apply le_trans _ (add_le_add (hx cuts.1) (hy cuts.2))
    rw [← Y.add]
    apply Y.mono
    intro v _ _
    linarith

private theorem top_total (hv : 0 ≤ v) (ht : v ≤ 2*z-1) (hz : z ≤ 1) :
    top A z U 1 v - top A z U (1-z) v =
      max (A.Q z U (2*z-1-v) - (1+(2*z-1-v))/2) 0 := by
  let t := 2*z-1-v
  let h := A.horiz z U (-t)
  let k := min (h-t) (z-t)
  let r := (1-t)/2
  have hr : 1-z ≤ r := by unfold r t; linarith
  have hr' : r ≤ 1 := by unfold r t; linarith
  have hu : k ≤ 1 := (min_le_right _ _).trans (by unfold t; linarith)
  have hkr : max r k ≤ 1 := max_le hr' hu
  have he : k = min h z - t := by
    unfold k
    rcases le_total h z with h' | h'
    · rw [min_eq_left h', min_eq_left (by linarith : h-t ≤ z-t)]
    · rw [min_eq_right h', min_eq_right (by linarith : z-t ≤ h-t)]
  change max (1-r) 0 - max (1-max r k) 0 -
    (max (1-z-r) 0 - max (1-z-max r k) 0) =
    max (min h z - (1+t)/2) 0
  rw [max_eq_left (sub_nonneg.mpr hr'), max_eq_left (sub_nonneg.mpr hkr),
    max_eq_right (sub_nonpos.mpr hr), max_eq_right (sub_nonpos.mpr (hr.trans (le_max_left _ _)))]
  have hrk : k-r = min h z - (1+t)/2 := by rw [he]; unfold r; ring
  rw [← hrk]
  rcases le_total r k with h' | h'
  · rw [max_eq_right h', max_eq_left (sub_nonneg.mpr h')]
    ring
  · rw [max_eq_left h', max_eq_right (sub_nonpos.mpr h')]
    ring

end Surplus

variable {A : Arm V} {z U : ℝ}

/-- The horizontal crossing uses only the surplus of the positive rows.
Here Y runs in reverse order with the coordinate v = 2z − 1 − t. -/
theorem front_exchange (X : Mesh (1-z) 1) (Y : Mesh 0 (2*z-1))
    (hz : 1/2 ≤ z) (hz' : z ≤ 1) (cuts : FrontCompatible A z U X Y) :
    Y.eval (fun v => max (A.Q z U (2*z-1-v) - (1+(2*z-1-v))/2) 0) ≤
    X.eval (fun x => rowSurplus z (A.vert z U x) x) := by
  apply le_trans _ (Surplus.exchange X Y hz hz' cuts)
  exact Y.mono (fun _ hv ht => (Surplus.top_total hv.le ht.le hz').ge)

end OrdinalMST.Window.Arm
