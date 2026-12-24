import OrdinalMST.General.Windows.Area
import OrdinalMST.General.Windows.ArmFallback

/-!
# Geometric obligations for a one-arm proof

It suffices to construct the two finite partitions and their geometric
slice data when there is a surviving interval starting strictly after A.
The threshold and the anchor are normalized only in the requested data.
-/

namespace OrdinalMST.Window

open OrdinalMST.Balance

/-- The second pass needs additional negative rows only if the first
cutoff left a small boundary and the second is unsaturated. -/
structure ArmProfiles (U area : ℝ) where
  z : ℝ
  cutoff : z^2 = 1/2
  M' : ℝ
  M : ℝ
  first : Profile (713/1000) U M' area
  second : Profile z U M area
  bridge : M' < (1+U)/2 → ∀ h : 2*z-1 < U, M < 3*z-1 →
    Nonempty (Further (second.neg h))

/-- This is the remaining interface between interval geometry and the
finite row calculations. The index i is the first surviving positive site. -/
def HasArmProfiles (V : Type*) [PseudoMetricSpace V] : Prop :=
  ∀ (F : Face V) (u : V) (s L A : ℝ) (b : V → ℝ),
    0 < s → 0 ≤ L → Ordered F →
    (∀ i ≤ F.n, dist u (F.site i) ≤ F.r i - (F.l 0 - L)) →
    PairCondition F s → b u = 0 → (∀ i, 0 ≤ b i) → (∀ i, b i ≤ dist i u) →
    (∀ i j, b j < dist i j → b i ≤ dist i j) → F.l 0 - L ≤ A →
    (∀ i ≤ F.n, A < F.l i → F.r i < A + s/2 → A + s ≤ F.r i + b (F.site i)) →
    ∀ i ≤ F.n, A < F.l i → F.r i < A + s/2 → (∀ j < i, F.l j ≤ A) →
    Nonempty (ArmProfiles (1-2*(F.r i-A)/s) (F.armArea L (A+s/2) / s^2))

theorem oneArm_of_profiles {V : Type*} [PseudoMetricSpace V] (rows : HasArmProfiles V) :
    OneArm V := by
  classical
  intro F u s L A b hs hL ord outside pairs hu hb hdist prop ha hsite
  by_cases h : ∃ i, i ≤ F.n ∧ A < F.l i ∧ F.r i < A+s/2
  · let i := Nat.find h
    have hi : i ≤ F.n ∧ A < F.l i ∧ F.r i < A+s/2 := Nat.find_spec h
    have hfirst : ∀ j < i, F.l j ≤ A := by
      intro j hj
      by_contra! hlt
      exact Nat.find_min h hj ⟨hj.le.trans hi.1, hlt,
        (ord.right j i hj.le hi.1).trans_lt hi.2.2⟩
    obtain ⟨r⟩ := rows F u s L A b hs hL ord outside pairs hu hb hdist prop ha hsite
      i hi.1 hi.2.1 hi.2.2 hfirst
    have ht : 0 ≤ 2*(F.r i-A)/s :=
      div_nonneg (by linarith only [ord.valid i hi.1, hi.2.1]) hs.le
    have bound := area_from_rows r.first (by linarith only [ht]) r.cutoff r.second r.bridge
    have hp := (le_div_iff₀ (pow_pos hs 2)).mp bound
    linarith only [hp]
  · apply ord.no_positive hL hs ha
    intro i hi hl
    exact le_of_not_gt (fun hr => h ⟨i, hi, hl, hr⟩)

end OrdinalMST.Window
