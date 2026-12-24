import OrdinalMST.General.Windows.Partitions

/-!
# Exchanging sums on a common partition

The partition resolving the horizontal ramps contains all the vertical
strip endpoints. Its vertical sum is therefore unchanged by subdividing
those strips. This gives one mesh on which both clipped sums agree.
-/

noncomputable section
namespace OrdinalMST.Balance

variable {l r a b c z : ℝ} {F H : ℝ → ℝ}

private def restrictBand (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if a < x ∧ x ≤ b then f x else 0

private theorem restrict_add (hab : a ≤ b) (hbc : b ≤ c) (f : ℝ → ℝ) :
    restrictBand a c f = fun x => restrictBand a b f x + restrictBand b c f x := by
  funext x
  unfold restrictBand
  rcases le_or_gt x b with h | h
  · simp [h, h.trans hbc, not_lt_of_ge h]
  · simp [h, hab.trans_lt h, not_le_of_gt h]

private def clampTo (a b x : ℝ) : ℝ := min b (max a x)
private def anti (s d x : ℝ) : ℝ := s*x^2/2 + d*x

/-- Midpoint quadrature on one affine piece restricted to a half-open
interval. The mesh resolves both endpoints, so its values exactly at
the endpoints never contribute to the sum. -/
private theorem affine_piece (Y : Mesh l r) (ha : Y.Cut a) (hb : Y.Cut b)
    {s d : ℝ} (hf : ∀ x, a < x → x < b → F x = s*x+d) :
    Y.eval (restrictBand a b F) =
      anti s d (clampTo a b r) - anti s d (clampTo a b l) := by
  induction Y with
  | @segment i j hij =>
    rcases eq_or_lt_of_le hij with he | ht
    · subst j
      simp [Mesh.eval]
    rw [Mesh.eval]
    unfold restrictBand clampTo
    change a ≤ i ∨ j ≤ a at ha
    change b ≤ i ∨ j ≤ b at hb
    rcases ha with ha | ha
    · rw [max_eq_right ha, max_eq_right (ha.trans hij)]
      rcases hb with hb | hb
      · rw [min_eq_left hb, min_eq_left (hb.trans hij),
          if_neg (show ¬(a < (i+j)/2 ∧ (i+j)/2 ≤ b) from fun h => by linarith [h.2])]
        ring
      · have h₁ : a < (i+j)/2 := by linarith
        have h₂ : (i+j)/2 < b := by linarith
        rw [min_eq_right hb, min_eq_right (hij.trans hb), if_pos ⟨h₁, h₂.le⟩,
          hf _ h₁ h₂]
        unfold anti
        ring
    · rw [max_eq_left ha, max_eq_left (hij.trans ha),
        if_neg (show ¬(a < (i+j)/2 ∧ (i+j)/2 ≤ b) from fun h => by linarith [h.1])]
      ring
  | split X Y hx hy =>
    rw [Mesh.eval, hx ha.1 hb.1, hy ha.2 hb.2]
    ring

private theorem affine_restrict (Y : Mesh l r) (ha : Y.Cut a) (hb : Y.Cut b)
    (hla : l ≤ a) (hab : a ≤ b) (hbr : b ≤ r) {s d : ℝ}
    (hf : ∀ x, a < x → x < b → F x = s*x+d) :
    Y.eval (restrictBand a b F) = (b-a)*F ((a+b)/2) := by
  rw [affine_piece Y ha hb hf]
  unfold clampTo anti
  rw [max_eq_left hla, min_eq_right hab, max_eq_right (hab.trans hbr), min_eq_left hbr]
  rcases eq_or_lt_of_le hab with he | ht
  · subst b
    ring
  · rw [hf _ (by linarith) (by linarith)]
    ring

/-- Each vertical strip is affine after clipping. The row partition has
a cut at every vertical endpoint, and so gives the same vertical total. -/
private theorem refine_vertical (X : Mesh a b) (Y : Mesh l r) (hc : Compatible z F X Y) :
    Y.eval (restrictBand a b (fun x => min (x-F x) z)) =
      X.eval (fun x => min (x-F x) z) := by
  induction X with
  | @segment i j hij =>
    obtain ⟨c, hlc, hci, hjr, hf, hcut, _, hi, _, hj, _⟩ := hc
    rw [Mesh.eval]
    rcases hcut with h | h
    · apply affine_restrict (s := 0) (d := z) Y hi hj (hlc.trans hci) hij hjr
      intro x hx hx'
      rw [hf x hx hx', min_eq_right (show z ≤ x-c by linarith)]
      ring
    · apply affine_restrict (s := 1) (d := -c) Y hi hj (hlc.trans hci) hij hjr
      intro x hx hx'
      rw [hf x hx hx', min_eq_left (show x-c ≤ z by linarith)]
      ring
  | split X X' hx hy =>
    rw [Mesh.eval, restrict_add X.ordered X'.ordered, Y.add, hx hc.1, hy hc.2]

/-- Either sum may be evaluated on the row partition. -/
theorem SlicePair.common_exchange (hs : SlicePair l r F H) (X Y : Mesh l r)
    (hz : 0 ≤ z) (cuts : Compatible z F X Y) :
    Y.eval (fun x => min (x-F x) z) = Y.eval (fun y => min (H y) z) := by
  rw [← hs.exchange X Y hz cuts, ← refine_vertical X Y cuts]
  have he : ∀ x, l < x → x < r →
      restrictBand l r (fun t => min (t-F t) z) x = min (x-F x) z := by
    intro x h₁ h₂
    exact if_pos ⟨h₁, h₂.le⟩
  exact le_antisymm (Y.mono fun x h₁ h₂ => (he x h₁ h₂).ge)
    (Y.mono fun x h₁ h₂ => (he x h₁ h₂).le)

end OrdinalMST.Balance

namespace OrdinalMST.Window.Arm
open OrdinalMST.Balance

variable {V : Type*} [PseudoMetricSpace V]

/-- Extra cuts can be imposed on the single mesh used for both sums. -/
theorem exists_common_exchange (a : Arm V) (z U : ℝ) (hz : 0 ≤ z) (ks : List ℝ) :
    ∃ Y : Mesh a.o 1, (∀ t ∈ ks, Y.Cut t) ∧
      Y.eval (fun x => min (x - a.env z U x) z) =
      Y.eval (fun y => min (a.horiz z U y) z) := by
  obtain ⟨X, Y, hc, _, hy⟩ := a.exists_compatible z U [] ks
  exact ⟨Y, hy, (a.slicePair z U).common_exchange X Y hz hc⟩

/-- One finite list of breakpoints suffices for the cancellation on
every further refinement, independently of the window-length function D. -/
theorem row_cancellation (a : Arm V) (z U : ℝ) (hz : 0 ≤ z) :
    ∃ ks : List ℝ, ∀ Y : Mesh a.o 1, (∀ t ∈ ks, Y.Cut t) → ∀ D : ℝ → ℝ,
      Y.eval (fun x => rowExcess z (x - a.env z U x) (a.horiz z U x) (D x)) =
        2 * Y.eval D := by
  obtain ⟨X, hX⟩ := Mesh.exists_cut a.breaks (a.anchor.trans zero_le_one)
  obtain ⟨X', ks, _, hxy⟩ := refine_steps z X (a.env_steps z U X le_rfl le_rfl hX)
  refine ⟨ks, ?_⟩
  intro Y hc D
  have he := (a.slicePair z U).common_exchange X' Y hz (hxy Y hc)
  have hd : (fun x => 2*D x) = fun x => D x + D x := by
    funext x
    exact two_mul _
  unfold rowExcess
  rw [Y.sub, Y.add, he, hd, Y.add]
  ring

/-- A lower bound of one quarter for the excess on every sufficiently
refined mesh gives the one-eighth bound on empty windows. -/
theorem one_eighth_of_excess (a : Arm V) (z U : ℝ) (hz : 0 ≤ z)
    (D : ℝ → ℝ) (area : ℝ) (js : List ℝ)
    (h : ∀ Y : Mesh a.o 1, (∀ t ∈ js, Y.Cut t) →
      1/4 ≤ Y.eval (fun x => rowExcess z (x - a.env z U x) (a.horiz z U x) (D x)) ∧
      Y.eval D ≤ area) : 1/8 ≤ area := by
  obtain ⟨ks, hk⟩ := a.row_cancellation z U hz
  obtain ⟨Y, hY⟩ := Mesh.exists_cut (js ++ ks) (a.anchor.trans zero_le_one)
  obtain ⟨he, hd⟩ := h Y (fun t ht => hY t (List.mem_append.mpr (Or.inl ht)))
  rw [hk Y (fun t ht => hY t (List.mem_append.mpr (Or.inr ht))) D] at he
  linarith only [he, hd]

end OrdinalMST.Window.Arm
end
