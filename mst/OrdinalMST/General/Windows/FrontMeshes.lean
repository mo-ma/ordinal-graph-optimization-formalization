import OrdinalMST.General.Windows.FrontExchange
import OrdinalMST.General.Windows.Partitions

/-!
# Partitions for the front-to-positive exchange

First partition the columns at all envelope jumps and two affine
transitions per strip. The resulting list of row cuts is sufficient on any
refinement, so it is available to the subsequent back-row exchange.
-/

noncomputable section
namespace OrdinalMST.Window.Arm

open Balance

variable {V : Type*} [PseudoMetricSpace V] {A : Arm V} {z U i j c : ℝ}

/-- The threshold 2*z-1+c is fixed throughout an open strip. The two
additional cuts in the column direction suffice for its two ramps. -/
private theorem front_strip (X : Mesh i j) (hi : 1-z ≤ i) (hj : j ≤ 1)
    (hc : ∀ x, i < x → x < j → A.env z U x = c)
    (h₁ : X.Cut (max 0 (2*z-1+c)-(2*z-1)+z))
    (h₂ : X.Cut ((max 0 (2*z-1+c)-(2*z-1)+1)/2)) (h₃ : X.Cut z) (h₄ : X.Cut (1/2)) :
    ∃ ks : List ℝ, ∀ Y : Mesh 0 (2*z-1),
      (∀ t ∈ ks, Y.Cut t) → FrontCompatible A z U X Y := by
  induction X with
  | @segment a b hab =>
    refine ⟨[2*z-1+c,2*z-1-z+a,2*z-1-1+2*a,2*z-1-z+b,2*z-1-1+2*b], ?_⟩
    intro Y hy
    refine ⟨c, hi, hj, hc, ?_, ?_, h₃, h₄, hy _ (by simp), hy _ (by simp),
      hy _ (by simp), hy _ (by simp), hy _ (by simp)⟩
    · change max 0 (2*z-1+c)-(2*z-1)+z ≤ a ∨ b ≤ max 0 (2*z-1+c)-(2*z-1)+z at h₁
      rcases h₁ with h | h
      · exact Or.inl (by linarith only [h])
      · exact Or.inr (by linarith only [h])
    · change (max 0 (2*z-1+c)-(2*z-1)+1)/2 ≤ a ∨ b ≤ (max 0 (2*z-1+c)-(2*z-1)+1)/2 at h₂
      rcases h₂ with h | h
      · exact Or.inl (by linarith only [h])
      · exact Or.inr (by linarith only [h])
  | split L R hl hr =>
    obtain ⟨ks, hk⟩ := hl hi (R.ordered.trans hj)
      (fun x ha hb => hc x ha (hb.trans_le R.ordered)) h₁.1 h₂.1 h₃.1 h₄.1
    obtain ⟨js, hj'⟩ := hr (hi.trans L.ordered) hj
      (fun x ha hb => hc x (L.ordered.trans_lt ha) hb) h₁.2 h₂.2 h₃.2 h₄.2
    refine ⟨ks ++ js, fun Y hy => ⟨hk Y ?_, hj' Y ?_⟩⟩
    · exact fun t ht => hy t (List.mem_append.mpr (.inl ht))
    · exact fun t ht => hy t (List.mem_append.mpr (.inr ht))

theorem refine_front (X : Mesh i j) (hi : 1-z ≤ i) (hj : j ≤ 1)
    (h : StepOn A.o 1 (A.env z U) X) :
    ∃ (X' : Mesh i j) (ks : List ℝ), (∀ t, X.Cut t → X'.Cut t) ∧
      ∀ Y : Mesh 0 (2*z-1), (∀ t ∈ ks, Y.Cut t) → FrontCompatible A z U X' Y := by
  induction X with
  | @segment a b hab =>
    obtain ⟨c, _, _, _, hc⟩ := h
    obtain ⟨X, hx⟩ := Mesh.exists_cut [max 0 (2*z-1+c)-(2*z-1)+z,(max 0 (2*z-1+c)-(2*z-1)+1)/2,z,1/2] hab
    obtain ⟨ks, hk⟩ := front_strip X hi hj hc (hx _ (by simp)) (hx _ (by simp))
      (hx _ (by simp)) (hx _ (by simp))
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


/-- Reflection preserves the midpoint rule, as well as the reflected
breakpoints. We only need existence, so no interval casts are exposed. -/
private theorem reverse_mesh (B : ℝ) (X : Mesh i j) :
    ∃ Y : Mesh (B-j) (B-i), (∀ v, X.Cut (B-v) → Y.Cut v) ∧
      ∀ f : ℝ → ℝ, Y.eval (fun v => f (B-v)) = X.eval f := by
  induction X with
  | @segment a b h =>
    refine ⟨Mesh.segment (sub_le_sub_left h B), ?_, ?_⟩
    · intro v hv
      change B-v ≤ a ∨ b ≤ B-v at hv
      change v ≤ B-b ∨ B-a ≤ v
      rcases hv with h | h
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · intro f
      rw [Mesh.eval, Mesh.eval, show B-((B-b+(B-a))/2) = (a+b)/2 by ring]
      ring
  | split L R hl hr =>
    obtain ⟨L', hc, he⟩ := hl
    obtain ⟨R', hc', he'⟩ := hr
    refine ⟨.split R' L', fun v hv => ⟨hc' v hv.2, hc v hv.1⟩, ?_⟩
    intro f
    rw [Mesh.eval, Mesh.eval, he f, he' f, add_comm]

/-- Refine the two positive intervals at all required column cuts.
The output list of horizontal breakpoints suffices for **any** partition
containing them, allowing later refinement for the back rows. -/
theorem exists_front_exchange (A : Arm V) (z U : ℝ) (hz : 1/2 ≤ z) (hz' : z ≤ 1)
    (ks : List ℝ) :
    ∃ (X : Mesh (1-z) (1/2)) (Y : Mesh (1/2) 1) (js : List ℝ),
      (∀ x ∈ ks, X.Cut x) ∧ (∀ y ∈ ks, Y.Cut y) ∧
      ∀ t : Mesh 0 (2*z-1), (∀ j ∈ js, t.Cut j) →
        t.eval (fun u => max (A.Q z U u - (1+u)/2) 0) ≤
          X.eval (fun x => rowSurplus z (A.vert z U x) x) +
          Y.eval (fun x => rowSurplus z (A.vert z U x) x) := by
  obtain ⟨X, hx⟩ := Mesh.exists_cut (A.breaks ++ ks) (show 1-z ≤ 1/2 by linarith)
  obtain ⟨Y, hy⟩ := Mesh.exists_cut (A.breaks ++ ks) (show (1:ℝ)/2 ≤ 1 by norm_num)
  have sx := A.env_steps z U X (by linarith only [hz', A.anchor]) (by norm_num)
    (fun t ht => hx t (List.mem_append.mpr (.inl ht)))
  have sy := A.env_steps z U Y (by linarith only [A.anchor]) le_rfl
    (fun t ht => hy t (List.mem_append.mpr (.inl ht)))
  obtain ⟨X', l, hold, hl⟩ := refine_front X le_rfl (by norm_num) sx
  obtain ⟨Y', r, hold', hr⟩ := refine_front Y (by linarith) le_rfl sy
  refine ⟨X', Y', (l ++ r).map (fun u => 2*z-1-u),
    fun t ht => hold t (hx t (List.mem_append.mpr (.inr ht))),
    fun t ht => hold' t (hy t (List.mem_append.mpr (.inr ht))), ?_⟩
  intro t ht
  have hh := reverse_mesh (2*z-1) t
  rw [sub_self, sub_zero] at hh
  obtain ⟨T, hc, he⟩ := hh
  have hcuts : ∀ u ∈ l ++ r, T.Cut u := fun u hu =>
    hc u (ht _ (List.mem_map.mpr ⟨u, hu, rfl⟩))
  have hcompat : FrontCompatible A z U (.split X' Y') T :=
    ⟨hl T (fun u hu => hcuts u (List.mem_append.mpr (.inl hu))),
      hr T (fun u hu => hcuts u (List.mem_append.mpr (.inr hu)))⟩
  rw [← he]
  exact front_exchange (.split X' Y') T hz hz' hcompat

end OrdinalMST.Window.Arm
