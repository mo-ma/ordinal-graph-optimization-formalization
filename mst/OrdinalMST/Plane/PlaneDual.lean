import OrdinalMST.Plane.PlaneLift

/-! # The dual forest argument without face enumeration

Two side labels are attached to each edge. For every chord there is a
coordinate separating its labels and constant across every other chord.
This cut property lets us prescribe a function at any one face, then
extend recursively across the chords. We use it on two sides of an
auxiliary path to retain the diameter term.
-/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical
variable {V F : Type*} [PseudoMetricSpace V]
variable (σ : Scan V) (S : Finset (V × V))
variable (lo hi : V × V → F)

def change (p : F → V → ℝ) (e : V × V) :=
  (p (hi e) e.2 - p (lo e) e.2) - (p (hi e) e.1 - p (lo e) e.1)

def SplitCuts (C : Finset (V × V)) : Prop :=
  ∀ e ∈ C, ∃ b : F → ℝ, b (lo e) ≠ b (hi e) ∧ ∀ d ∈ C, d ≠ e → b (lo d) = b (hi d)

def Safe (A : Finset (V × V)) (q : V → ℝ) : Prop :=
  (∀ f ∈ S, Fits q f) ∧ ∀ f ∈ chords σ S, f ∉ A → Fits q f

/-- The prescribed function must fit all chords in the current set.
The allowed family also fits each chord yet to be added by the caller. -/
theorem extend (cuts : SplitCuts lo hi (chords σ S))
    (A : Finset (V × V)) (sub : A ⊆ chords σ S)
    (root : F) (q : V → ℝ)
    (bad : Finset (V × V)) (outsideA : Disjoint bad A)
    (safe : Safe σ S bad q) :
    ∃ p : F → V → ℝ, p root = q ∧ (∀ i, Safe σ S (bad ∪ A) (p i)) ∧
      ∀ e ∈ A, change lo hi p e ≤ -gap σ S e := by
  induction A using Finset.induction_on generalizing root q bad with
  | empty =>
    refine ⟨fun _ => q, rfl, fun _ => ?_, by simp⟩
    simpa using safe
  | @insert e A he ih =>
    have hc := sub (Finset.mem_insert_self e A)
    obtain ⟨b, diff, keep⟩ := cuts e hc
    have sub' : A ⊆ chords σ S := fun f h => sub (Finset.mem_insert_of_mem h)
    have hdis : Disjoint bad A := outsideA.mono_right (Finset.subset_insert _ _)
    have hb : e ∉ bad := fun h => Finset.disjoint_left.mp outsideA h (Finset.mem_insert_self _ _)
    obtain ⟨p₀, hp₀, good₀, cost₀⟩ := ih sub' root q bad hdis safe
    have fit : ∀ i, |p₀ i e.2 - p₀ i e.1| ≤ w e :=
      fun i => (good₀ i).2 e hc (by simp [he,hb])
    let g := raiseAt σ S e
    have hg : Safe σ S {e} g := by
      refine ⟨fun f hf => raise_fits σ S hc (pay_ge σ S hf), ?_⟩
      intro f hf hn
      apply raise_fits σ S hc
      intro hj
      exact False.elim (hn (Finset.mem_singleton.mpr (unique_join σ S hc hf hj)))
    have ds : Disjoint ({e} : Finset (V × V)) A := by simp [he]
    have aux (p₁ : F → V → ℝ) (good₁ : ∀ i, Safe σ S ({e} ∪ A) (p₁ i))
        (cost₁ : ∀ d ∈ A, change lo hi p₁ d ≤ -gap σ S d)
        (c : ℝ) (hr : b root ≠ c)
        (target : change lo hi (fun i => if b i = c then p₁ i else p₀ i) e ≤ -gap σ S e) :
        ∃ p : F → V → ℝ, p root = q ∧ (∀ i, Safe σ S (bad ∪ insert e A) (p i)) ∧
          ∀ d ∈ insert e A, change lo hi p d ≤ -gap σ S d := by
      refine ⟨fun i => if b i = c then p₁ i else p₀ i, by simp [hr,hp₀], ?_, ?_⟩
      · intro i
        dsimp only
        split
        · refine ⟨(good₁ i).1, fun f hf hn => (good₁ i).2 f hf ?_⟩
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
          tauto
        · refine ⟨(good₀ i).1, fun f hf hn => (good₀ i).2 f hf ?_⟩
          simp only [Finset.mem_union, Finset.mem_insert] at hn ⊢
          tauto
      · intro d hd
        rcases Finset.mem_insert.mp hd with rfl|hm
        · exact target
        have eq := keep d (sub' hm) (fun h => he (h ▸ hm))
        by_cases h : b (hi d) = c
        · simpa only [change, eq, if_pos h] using cost₁ d hm
        · simpa only [change, eq, if_neg h] using cost₀ d hm
    have jump := raised σ S hc
    change g e.2 - g e.1 = _ at jump
    by_cases h : b root = b (hi e)
    · obtain ⟨p, hp,good,cost⟩ := ih sub' (lo e) g {e} ds hg
      apply aux p good cost (b (lo e)) (h ▸ diff.symm)
      simp only [change, if_neg diff.symm, ite_true, hp]
      linarith only [jump, (abs_le.mp (fit (hi e))).2]
    · have hn : Safe σ S {e} (fun i => -g i) :=
        ⟨fun f hf => fits_neg (hg.1 f hf), fun f hf hne => fits_neg (hg.2 f hf hne)⟩
      obtain ⟨p, hp,good,cost⟩ := ih sub' (hi e) _ {e} ds hn
      apply aux p good cost (b (hi e)) h
      simp only [change, if_neg diff, ite_true, hp]
      linarith only [jump, (abs_le.mp (fit (lo e))).1]

end OrdinalMST.Plane
end
