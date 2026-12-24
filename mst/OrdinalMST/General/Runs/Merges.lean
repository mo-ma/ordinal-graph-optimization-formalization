import OrdinalMST.General.Chains.Projection
import OrdinalMST.General.Runs.RunWindows
import OrdinalMST.General.Potential.Trace

/-!
# From comparison-tree occurrences to actual accepted edges

A covered side of an accepted edge has a live run for each site
whose chain top lies outside the component. Which occurrence pays for
the edge follows from the projection lemma, not from a specified price.
-/

noncomputable section

namespace OrdinalMST

open Window
open scoped Classical

variable {V : Type*} [PseudoMetricSpace V]

namespace RootedTree

variable [Fintype V] (T : RootedTree V)

/-- Geometric information on an occurrence. The representative may have
been removed from the list of retained intervals. No labels or inequality
on the merge price appear here. -/
def Witness (C : V → Prop) (v : V) (u : Run) : Prop :=
  ∃ (sites : List (V × ℝ)) (lv rv : ℝ) (F : Face V) (cuts : Finset ℝ),
    RunHistory T.attachment sites u.L u.R (area F.l F.r F.n) u.E u.H u.h ∧
    (v,rv-lv) ∈ sites ∧ Ordered F ∧ Placed F v lv rv ∧
    (∃ a, Exterior F C v rv u.L a) ∧
    (T.chord (T.owner v)/2 ≤ u.R ∨ ∃ a, Exterior F.rev C v (-lv) u.R a) ∧
    Registered F cuts ∧ (∀ X ∈ cuts, u.h < X)

/-- The run list covers every live occurrence on this side. -/
def Covered (rank : V → V → ℕ) (x y : V) (us : List Run) : Prop :=
  let C := Before rank (rank x y) x
  ¬ C T.root ∧ ∀ v, C v → ¬ C (T.top v) → ∃ u ∈ us, T.Witness C v u

theorem covered_price (one : OneArm V) {rank : V → V → ℕ} (legal : LegalOrder rank)
    {x y : V} {us : List Run} (acc : Accepted rank x y)
    (cov : T.Covered rank x y us) : dist x y ≤ peak us := by
  obtain ⟨b,v,labels,here,away,hσ,hg,hD⟩ := T.project_accepted legal acc cov.1
  obtain ⟨u,hu,sites,lv,rv,F,cuts,hist,hv,ord,place,left,right,reg,exh⟩ :=
    cov.2 v here away
  have hr : dist x y / 2 ≤ u.R ∨
      ∃ a, Exterior F.rev (Before rank (rank x y) x) v (-lv) u.R a := by
    rcases right with h | h
    · exact Or.inl (by linarith only [hg, hD, h])
    · exact Or.inr h
  exact (hist.price_of_windows hv hσ cuts labels exh one ord place left hr rfl reg).trans
    (peak_member hu)

/-- A single initial run for every incoming edge. -/
private theorem right_nonneg (v : V) : 0 ≤ T.right v := by
  unfold right
  exact add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg)
    (Finset.sum_nonneg fun _ _ => by unfold chord; positivity)

def single (v : V) : Run :=
  let hL : 0 ≤ T.weight v := dist_nonneg
  let hR : 0 ≤ T.right v := T.right_nonneg v
  let hH := T.attachment_nonneg v
  let U := (0:ℝ) + (118/100)^2 * T.attachment v ^ 2
  let ht := exists_height hL hR (show 0 ≤ U by unfold U; positivity)
  ⟨T.weight v, T.right v, T.attachment v, 0, ht.choose, hL, hR, hH, le_rfl, ht.choose_spec⟩

def initial : Forest :=
  ⟨true, []⟩ :: T.sites.toList.map fun v => ⟨false, [T.single v]⟩

theorem initial_fresh : Fresh T.initial := by
  intro c hc u hu
  rcases List.mem_cons.mp hc with rfl | h
  · exact False.elim (List.not_mem_nil hu)
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
    have he : u = T.single v := List.mem_singleton.mp hu
    rw [he]
    rfl

theorem initial_ends : initialEnds T.initial = T.ends := by
  simp [initialEnds, initial, runEnds, single, ends, Function.comp_def]

theorem initial_attachments : initialAttach T.initial = T.attachments := by
  simp [initialAttach, initial, runAttach, single, attachments, Function.comp_def]

end RootedTree

end OrdinalMST

end
