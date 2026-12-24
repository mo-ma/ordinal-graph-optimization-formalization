import OrdinalMST.Plane.PlaneDual

/-! # Summation over the two sides of every edge -/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical
variable {V F : Type*} [PseudoMetricSpace V] (σ : Scan V) (S : Finset (V × V))

def edges := S ∪ chords σ S

theorem apart : Disjoint S (chords σ S) :=
  Finset.disjoint_left.mpr fun _ h he => not_tree σ S he h

/-- Signed side incidences cancel at every vertex, except for the two
sides of a slit from a to b through the unbounded face. For a sphere
with no distinguished face one may take a = b. -/
def Balance (E : Finset (V × V)) (lo hi : V × V → F) (bot top : F) (a b : V) :=
  ∀ p : F → V → ℝ, (∑ e ∈ E, change lo hi p e) =
    (p top b - p bot b) - (p top a - p bot a)

theorem two_roots (lo hi : V × V → F) (cuts : SplitCuts lo hi (chords σ S))
    (bot top : F) (sep : F → ℝ) (ht : sep bot ≠ sep top)
    (hs : ∀ e ∈ chords σ S, sep (lo e) = sep (hi e)) (a : V) :
    ∃ p : F → V → ℝ, p top = dist a ∧ p bot = (fun i => -dist a i) ∧
      (∀ i, ∀ e ∈ S, Fits (p i) e) ∧
      ∀ e ∈ chords σ S, change lo hi p e ≤ -gap σ S e := by
  have hp : Safe σ S ∅ (dist a) :=
    ⟨fun e _ => fits_dist a e, fun e _ _ => fits_dist a e⟩
  have hn : Safe σ S ∅ (fun i => -dist a i) :=
    ⟨fun e _ => fits_neg (fits_dist a e), fun e _ _ => fits_neg (fits_dist a e)⟩
  obtain ⟨p, ptop, pp, pc⟩ :=
    extend σ S lo hi cuts _ (Finset.Subset.refl _) top _ ∅ (by simp) hp
  obtain ⟨q, qbot, qp, qc⟩ :=
    extend σ S lo hi cuts _ (Finset.Subset.refl _) bot _ ∅ (by simp) hn
  refine ⟨fun i => if sep i = sep top then p i else q i, by simp [ptop], by simp [ht,qbot], ?_, ?_⟩
  · intro i
    dsimp only
    split
    · exact (pp i).1
    · exact (qp i).1
  · intro e he
    by_cases h : sep (hi e) = sep top
    · simpa only [change, hs e he, if_pos h] using pc e he
    · simpa only [change, hs e he, if_neg h] using qc e he

theorem side_bound (lo hi : V × V → F) (cuts : SplitCuts lo hi (chords σ S))
    (bot top : F) (sep : F → ℝ) (ht : sep bot ≠ sep top)
    (hs : ∀ e ∈ chords σ S, sep (lo e) = sep (hi e)) (a b : V)
    (balance : Balance (edges σ S) lo hi bot top a b) :
    edgeCost σ.output ≤ 3 * (∑ e ∈ S, w e) - 2 * dist a b := by
  obtain ⟨p,pt,pb,good,savings⟩ := two_roots σ S lo hi cuts bot top sep ht hs a
  have total := balance p
  simp only [edges, Finset.sum_union (apart σ S), pt, pb, dist_self] at total
  have tree : ∑ e ∈ S, change lo hi p e ≤ ∑ e ∈ S, 2 * w e := by
    refine Finset.sum_le_sum fun e he => ?_
    unfold change
    linarith only [(abs_le.mp (good (hi e) e he)).2, (abs_le.mp (good (lo e) e he)).1]
  rw [← Finset.mul_sum] at tree
  have rest := Finset.sum_le_sum savings
  rw [Finset.sum_neg_distrib] at rest
  linarith only [total, tree, rest, price_bound σ S]

end OrdinalMST.Plane
end
