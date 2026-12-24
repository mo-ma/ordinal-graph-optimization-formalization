import OrdinalMST.General.Windows.LossExchange
import OrdinalMST.General.Windows.Partitions

/-!
# Resolving the clipped-loss breakpoints

First partition the columns at all envelope jumps and two affine
transitions per strip. Then partition the middle rows at the five required
heights for each resulting column. Both partitions may be required to
include any additional finite collection of cuts.
-/

noncomputable section
namespace OrdinalMST.Window.Arm

open Balance

variable {V : Type*} [PseudoMetricSpace V] {A : Arm V} {z U i j c : ℝ}

/-- The threshold U+c is fixed throughout an open strip. The two
additional cuts in the column direction suffice for its two ramps. -/
private theorem loss_strip (X : Mesh i j) (hi : 0 ≤ i) (hj : j ≤ 1-z)
    (hc : ∀ x, i < x → x < j → A.env z U x = c)
    (h₁ : X.Cut (max 0 (U+c)-U+z))
    (h₂ : X.Cut ((max 0 (U+c)-U+1)/2)) :
    ∃ ks : List ℝ, ∀ Y : Mesh 0 (U-(2*z-1)),
      (∀ t ∈ ks, Y.Cut t) → LossCompatible A z U X Y := by
  induction X with
  | @segment a b hab =>
    refine ⟨[U+c,U-z+a,U-1+2*a,U-z+b,U-1+2*b], ?_⟩
    intro Y hy
    refine ⟨c, hi, hj, hc, ?_, ?_, hy _ (by simp), hy _ (by simp),
      hy _ (by simp), hy _ (by simp), hy _ (by simp)⟩
    · change max 0 (U+c)-U+z ≤ a ∨ b ≤ max 0 (U+c)-U+z at h₁
      rcases h₁ with h | h
      · exact Or.inl (by linarith only [h])
      · exact Or.inr (by linarith only [h])
    · change (max 0 (U+c)-U+1)/2 ≤ a ∨ b ≤ (max 0 (U+c)-U+1)/2 at h₂
      rcases h₂ with h | h
      · exact Or.inl (by linarith only [h])
      · exact Or.inr (by linarith only [h])
  | split L R hl hr =>
    obtain ⟨ks, hk⟩ := hl hi (R.ordered.trans hj)
      (fun x ha hb => hc x ha (hb.trans_le R.ordered)) h₁.1 h₂.1
    obtain ⟨js, hj'⟩ := hr (hi.trans L.ordered) hj
      (fun x ha hb => hc x (L.ordered.trans_lt ha) hb) h₁.2 h₂.2
    refine ⟨ks ++ js, fun Y hy => ⟨hk Y ?_, hj' Y ?_⟩⟩
    · exact fun t ht => hy t (List.mem_append.mpr (.inl ht))
    · exact fun t ht => hy t (List.mem_append.mpr (.inr ht))

theorem refine_loss (X : Mesh i j) (hi : 0 ≤ i) (hj : j ≤ 1-z)
    (h : StepOn A.o 1 (A.env z U) X) :
    ∃ (X' : Mesh i j) (ks : List ℝ), (∀ t, X.Cut t → X'.Cut t) ∧
      ∀ Y : Mesh 0 (U-(2*z-1)), (∀ t ∈ ks, Y.Cut t) → LossCompatible A z U X' Y := by
  induction X with
  | @segment a b hab =>
    obtain ⟨c, _, _, _, hc⟩ := h
    obtain ⟨X, hx⟩ := Mesh.exists_cut [max 0 (U+c)-U+z,(max 0 (U+c)-U+1)/2] hab
    obtain ⟨ks, hk⟩ := loss_strip X hi hj hc (hx _ (by simp)) (hx _ (by simp))
    refine ⟨X, ks, ?_, hk⟩
    intro t ht
    change t ≤ a ∨ b ≤ t at ht
    exact ht.elim X.cut_left X.cut_right
  | split L R hl hr =>
    obtain ⟨L', ks, hL, hk⟩ := hl hi (R.ordered.trans hj) h.1
    obtain ⟨R', js, hR, hj'⟩ := hr (hi.trans L.ordered) hj h.2
    refine ⟨.split L' R', ks ++ js, fun t ht => ⟨hL t ht.1, hR t ht.2⟩, ?_⟩
    intro Y hy
    exact ⟨hk Y (fun t ht => hy t (List.mem_append.mpr (.inl ht))),
      hj' Y (fun t ht => hy t (List.mem_append.mpr (.inr ht)))⟩

/-- Exact loss exchange on partitions resolving arbitrary extra cuts. -/
theorem exists_loss_exchange (w : First A U) (hz : 1/2 ≤ z) (hz' : z ≤ 713/1000)
    (hU : 2*z-1 ≤ U) (ks js : List ℝ) :
    ∃ (X : Mesh 0 (1-z)) (Y : Mesh 0 (U-(2*z-1))),
      (∀ x ∈ ks, X.Cut x) ∧ (∀ y ∈ js, Y.Cut y) ∧ LossCompatible A z U X Y ∧
      X.eval (fun x => rowLoss z (A.vert z U x) U x) =
        Y.eval (fun v => lost z (U-v) (A.horiz z U (-(U-v)))) := by
  obtain ⟨X, hx⟩ := Mesh.exists_cut (A.breaks ++ ks) (show 0 ≤ 1-z by linarith)
  have hstep := A.env_steps z U X A.anchor (by linarith)
    (fun t ht => hx t (List.mem_append.mpr (.inl ht)))
  obtain ⟨X', extra, hold, hm⟩ := refine_loss X le_rfl le_rfl hstep
  obtain ⟨Y, hy⟩ := Mesh.exists_cut (extra ++ js) (sub_nonneg.mpr hU)
  have compat := hm Y (fun t ht => hy t (List.mem_append.mpr (.inl ht)))
  refine ⟨X', Y, fun t ht => hold t (hx t (List.mem_append.mpr (.inr ht))),
    fun t ht => hy t (List.mem_append.mpr (.inr ht)), compat, ?_⟩
  have hu : U ≤ 1 := by linarith only [w.scale, w.pos, A.ord.valid _ w.keep.1]
  exact loss_exchange X' Y hz hu
    (fun t ht ht' => reaches w.keep w.pos w.scale hz' (by linarith only [hz, ht]) ht')
    compat

end OrdinalMST.Window.Arm
