import OrdinalMST.General.Windows.Slices
import OrdinalMST.General.Windows.RowTotals

/-!
# Exact exchange of clipped slices on finite meshes

The envelope is constant on each open column strip. The row length can
be defined by a supremum and need not attain it. In each strip we integrate
a difference of clipped linear functions. Summing the strip identities
telescopes the horizontal contributions. The compatible partition is an
explicit input.
-/

noncomputable section
namespace OrdinalMST.Balance

/-- A vertical strip [a,b] has a constant envelope c in its interior.
The vertical partition resolves the transition at c+z. The horizontal
partition resolves the step at c and both endpoints of each clipped ramp. -/
def Compatible {l r : ℝ} (z : ℝ) (F : ℝ → ℝ) :
    {a b : ℝ} → Mesh a b → Mesh l r → Prop
  | a, b, .segment _, Y =>
      ∃ c, l ≤ c ∧ c ≤ a ∧ b ≤ r ∧ (∀ x, a < x → x < b → F x = c) ∧
        (c+z ≤ a ∨ b ≤ c+z) ∧ Y.Cut c ∧ Y.Cut a ∧ Y.Cut (a-z) ∧
        Y.Cut b ∧ Y.Cut (b-z)
  | _, _, .split X X', Y => Compatible z F X Y ∧ Compatible z F X' Y

/-- It suffices to relate interiors of the slices. The upper endpoint
of a horizontal slice need not belong to the region. -/
structure SlicePair (l r : ℝ) (F H : ℝ → ℝ) : Prop where
  bounds : ∀ y, l < y → y < r → 0 ≤ H y ∧ H y ≤ r-y
  fromRow : ∀ x y, l < y → y < r → y < x → x-y < H y → F x < y
  toRow : ∀ x y, l < y → y < r → y < x → x ≤ r → F x < y → x-y ≤ H y

namespace Strip

variable {l r a b c z y : ℝ} {F H : ℝ → ℝ}

/-- Horizontal length up to a given endpoint x, inside the diagonal band. -/
def ramp (z x y : ℝ) := min (max (x-y) 0) z

/-- Integral of a clipped ramp from y to infinity. -/
def prim (z x y : ℝ) := (max (x-y) 0 ^ 2 - max (x-z-y) 0 ^ 2)/2

private theorem ramp_eq (hz : 0 ≤ z) (x y : ℝ) :
    ramp z x y = max (x-y) 0 - max (x-z-y) 0 := by
  unfold ramp
  rcases le_total (x-y) z with h | h
  · rw [min_eq_left (max_le h hz), max_eq_right (show x-z-y ≤ 0 by linarith), sub_zero]
  · rw [max_eq_left (hz.trans h), min_eq_right h,
      max_eq_left (show 0 ≤ x-z-y by linarith)]
    ring

private theorem ramp_sum (Y : Mesh l r) (hz : 0 ≤ z) (hb : Y.Cut b) (hb' : Y.Cut (b-z)) :
    Y.eval (ramp z b) = prim z b l - prim z b r := by
  have he : ramp z b = fun y => max (b-y) 0 - max (b-z-y) 0 :=
    funext (ramp_eq hz b)
  rw [he, Y.sub, Y.hinge hb, Y.hinge hb']
  unfold prim
  ring

private theorem prim_zero (hz : 0 ≤ z) (h : b ≤ r) : prim z b r = 0 := by
  unfold prim
  rw [max_eq_right (sub_nonpos.mpr h), max_eq_right (show b-z-r ≤ 0 by linarith)]
  ring

/-- Exact integral of one column strip, whose midpoint is m. -/
private theorem column (hca : c ≤ a) (hab : a ≤ b)
    (hcut : c+z ≤ a ∨ b ≤ c+z) :
    (b-a) * min ((a+b)/2-c) z = prim z b c - prim z a c := by
  unfold prim
  rw [max_eq_left (sub_nonneg.mpr (hca.trans hab)), max_eq_left (sub_nonneg.mpr hca)]
  rcases hcut with h | h
  · rw [min_eq_right (show z ≤ (a+b)/2-c by linarith),
      max_eq_left (show 0 ≤ b-z-c by linarith), max_eq_left (show 0 ≤ a-z-c by linarith)]
    ring
  · rw [min_eq_left (show (a+b)/2-c ≤ z by linarith),
      max_eq_right (show b-z-c ≤ 0 by linarith), max_eq_right (show a-z-c ≤ 0 by linarith)]
    ring

/-- The horizontal contribution between x = a and x = b. -/
def piece (z a b : ℝ) (H : ℝ → ℝ) (y : ℝ) :=
  ramp (min (H y) z) b y - ramp (min (H y) z) a y

private theorem piece_zero (hs : SlicePair l r F H) (hl : l < y) (hr : y < r)
    (hF : ∀ x, a < x → x < b → F x = c) (hca : c ≤ a) (hab : a < b) (hy : y ≤ c) :
    piece z a b H y = 0 := by
  have hu : H y ≤ max (a-y) 0 := by
    by_contra! hh
    have ha := (max_lt_iff.mp hh).1
    have hp := (max_lt_iff.mp hh).2
    have hmid : max a y < min b (H y + y) :=
      max_lt (lt_min hab (by linarith)) (lt_min (by linarith) (by linarith))
    obtain ⟨x, hx, hx'⟩ := exists_between hmid
    obtain ⟨ha', hy'⟩ := max_lt_iff.mp hx
    obtain ⟨hb', hh'⟩ := lt_min_iff.mp hx'
    have h := hs.fromRow x y hl hr hy' (by linarith)
    rw [hF x ha' hb'] at h
    exact (not_le_of_gt h) hy
  have ha := (min_le_left (H y) z).trans hu
  have hb := ha.trans (max_le_max (sub_le_sub_right hab.le y) le_rfl)
  unfold piece ramp
  rw [min_eq_right hb, min_eq_right ha, sub_self]

private theorem piece_full (hs : SlicePair l r F H) (hl : l < y) (hr : y < r)
    (hF : ∀ x, a < x → x < b → F x = c) (hab : a < b) (hbr : b ≤ r) (hy : c < y) :
    piece z a b H y = ramp z b y - ramp z a y := by
  have hb : max (b-y) 0 ≤ H y := by
    have h0 := (hs.bounds y hl hr).1
    refine max_le ?_ h0
    by_contra! ht
    obtain ⟨x, hx, hx'⟩ := exists_between (show max a (H y + y) < b from
      max_lt hab (by linarith))
    obtain ⟨ha, hh⟩ := max_lt_iff.mp hx
    have he : F x < y := (hF x ha hx').trans_lt hy
    have h := hs.toRow x y hl hr (by linarith) (hx'.le.trans hbr) he
    linarith
  have ha := (max_le_max (sub_le_sub_right hab.le y) (le_refl (0 : ℝ))).trans hb
  unfold piece ramp
  rw [← min_assoc, min_eq_left hb, ← min_assoc, min_eq_left ha]

/-- A horizontal mesh computes the integral on every subinterval by
subtracting the two ramps at its endpoints. A cut at c allows a jump there. -/
private theorem horizontal {i j : ℝ} (Y : Mesh i j) (hz : 0 ≤ z)
    (hs : SlicePair l r F H) (hli : l ≤ i) (hjr : j ≤ r)
    (hF : ∀ x, a < x → x < b → F x = c)
    (hca : c ≤ a) (hab : a < b) (hbr : b ≤ r)
    (hc : Y.Cut c) (ha : Y.Cut a) (ha' : Y.Cut (a-z))
    (hb : Y.Cut b) (hb' : Y.Cut (b-z)) :
    Y.eval (piece z a b H) =
      (prim z b (max i c) - prim z a (max i c)) -
      (prim z b (max j c) - prim z a (max j c)) := by
  induction Y with
  | @segment i j hij =>
    rcases eq_or_lt_of_le hij with heq | hlt
    · subst j
      simp [Mesh.eval]
    have h₁ : l < (i+j)/2 := by linarith
    have h₂ : (i+j)/2 < r := by linarith
    change c ≤ i ∨ j ≤ c at hc
    rcases hc with hc | hc
    · rw [max_eq_left hc, max_eq_left (hc.trans hij)]
      have he : (Mesh.segment hij).eval (piece z a b H) =
          (Mesh.segment hij).eval (ramp z b) - (Mesh.segment hij).eval (ramp z a) := by
        simp only [Mesh.eval]
        rw [piece_full hs h₁ h₂ hF hab hbr (by linarith)]
        ring
      rw [he, ramp_sum _ hz hb hb', ramp_sum _ hz ha ha']
      ring
    · rw [max_eq_right (hij.trans hc), max_eq_right hc, Mesh.eval,
        piece_zero hs h₁ h₂ hF hca hab (by linarith)]
      ring
  | split X Y hx hy =>
    rw [Mesh.eval, hx hli (Y.ordered.trans hjr) hc.1 ha.1 ha'.1 hb.1 hb'.1,
      hy (hli.trans X.ordered) hjr hc.2 ha.2 ha'.2 hb.2 hb'.2]
    ring

/-- Exchange vertical and horizontal sums on a subrange of columns. -/
private theorem exchange_strip (X : Mesh a b) (Y : Mesh l r) (hz : 0 ≤ z)
    (hs : SlicePair l r F H) (cuts : Compatible z F X Y) :
    X.eval (fun x => min (x-F x) z) = Y.eval (piece z a b H) := by
  induction X with
  | @segment a b hab =>
    obtain ⟨c, hlc, hca, hbr, hF, hc, hc', ha, ha', hb, hb'⟩ := cuts
    rcases eq_or_lt_of_le hab with heq | hlt
    · subst b
      rw [Mesh.eval, sub_self, zero_mul]
      have zero : piece z a a H = fun _ => 0 := by funext; simp [piece]
      rw [zero]
      have he : (fun _ : ℝ => (0:ℝ)) = fun x => 0*x + 0 := by funext; ring
      rw [he, Y.affine]
      ring
    have hr := horizontal Y hz hs le_rfl le_rfl hF hca hlt hbr hc' ha ha' hb hb'
    rw [Mesh.eval, hF _ (by linarith) (by linarith), column hca hab hc, hr, max_eq_right hlc,
      max_eq_left (hca.trans (hab.trans hbr)), prim_zero hz hbr, prim_zero hz (hab.trans hbr)]
    ring
  | split X X' ih jh =>
    rw [Mesh.eval, ih cuts.1, jh cuts.2, ← Y.add]
    apply congrArg Y.eval
    funext y
    unfold piece
    ring

end Strip

/-- Exact Fubini identity for compatible partitions of a clipped
staircase under the diagonal. -/
theorem SlicePair.exchange {l r z : ℝ} {F H : ℝ → ℝ} (hs : SlicePair l r F H)
    (X Y : Mesh l r) (hz : 0 ≤ z) (cuts : Compatible z F X Y) :
    X.eval (fun x => min (x-F x) z) = Y.eval (fun y => min (H y) z) := by
  rw [Strip.exchange_strip X Y hz hs cuts]
  have he : ∀ y, l < y → y < r → Strip.piece z l r H y = min (H y) z := by
    intro y h₁ h₂
    obtain ⟨hlo, hhi⟩ := hs.bounds y h₁ h₂
    unfold Strip.piece Strip.ramp
    rw [max_eq_left (sub_nonneg.mpr h₂.le), min_eq_right ((min_le_left _ _).trans hhi),
      max_eq_right (sub_nonpos.mpr h₁.le), min_eq_left (le_min hlo hz), sub_zero]
  exact le_antisymm (Y.mono fun y h₁ h₂ => (he y h₁ h₂).le)
    (Y.mono fun y h₁ h₂ => (he y h₁ h₂).ge)

end OrdinalMST.Balance

namespace OrdinalMST.Window.Arm
open OrdinalMST.Balance

variable {V : Type*} [PseudoMetricSpace V]

theorem slicePair (a : Arm V) (z U : ℝ) :
    SlicePair a.o 1 (a.env z U) (a.horiz z U) where
  bounds y _ hy := ⟨sub_nonneg.mpr (le_csSup (a.row_bdd z U y) (Or.inl rfl)),
    a.horiz_le z U hy.le⟩
  fromRow _ _ _ _ hxy h := horiz_to_env hxy h
  toRow _ _ _ _ hxy hx he := env_to_horiz hxy hx he

/-- Clipped vertical and horizontal sums agree for the actual envelope. -/
theorem exchange (a : Arm V) (z U : ℝ) (X Y : Mesh a.o 1) (hz : 0 ≤ z)
    (cuts : Compatible z (a.env z U) X Y) :
    X.eval (fun x => min (x - a.env z U x) z) =
      Y.eval (fun y => min (a.horiz z U y) z) :=
  (a.slicePair z U).exchange X Y hz cuts

end OrdinalMST.Window.Arm
end
