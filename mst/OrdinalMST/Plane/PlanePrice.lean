import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import OrdinalMST.Core.Comparison

/-! # Prices for a plane union of trees

We can charge a merge the **sum** of the lengths of comparison edges
first connected at this merge. This avoids choosing a longest edge.
The remaining price is witnessed by a real function on the sites.
-/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical
variable {V : Type*} [PseudoMetricSpace V] (σ : Scan V) (S : Finset (V × V))

def joins (e f : V × V) : Prop :=
  let k := σ.rank e.1 e.2
  Before σ.rank (k+1) f.1 f.2 ∧ ¬ Before σ.rank k f.1 f.2

def pay (e : V × V) := ∑ f ∈ S, if joins σ e f then w f else 0
def gap (e : V × V) := max (w e - pay σ S e) 0
def chords := σ.output.toFinset.filter (fun e => 0 < gap σ S e)

theorem pay_nn (e : V × V) : 0 ≤ pay σ S e :=
  Finset.sum_nonneg fun f _ => by split <;> simp [w_nn]

theorem pay_ge {e f : V × V} (hf : f ∈ S) (hj : joins σ e f) : w f ≤ pay σ S e := by
  unfold pay
  have h := Finset.single_le_sum
    (f := fun t => if joins σ e t then w t else 0)
    (fun i _ => by dsimp only; split <;> simp [w_nn]) hf
  simpa [hj] using h

theorem acc {e : V × V} (he : e ∈ σ.output.toFinset) : Accepted σ.rank e.1 e.2 :=
  accepted_iff_not_forestConnected.mpr ((σ.mem_output e).mp (List.mem_toFinset.mp he)).2

theorem joining_rank {e d f : V × V} (he : joins σ e f) (hd : joins σ d f) :
    σ.rank e.1 e.2 = σ.rank d.1 d.2 := by
  rcases lt_trichotomy (σ.rank e.1 e.2) (σ.rank d.1 d.2) with h|h|h
  · exact (hd.2 (he.1.mono h)).elim
  · exact h
  · exact (he.2 (hd.1.mono h)).elim

theorem rank_inj {e d : V × V} (he : e ∈ σ.output.toFinset) (hd : d ∈ σ.output.toFinset)
    (eq : σ.rank e.1 e.2 = σ.rank d.1 d.2) : e = d := by
  have aux {l : List (V × V)}
      (h : l.Pairwise (fun a b => σ.rank a.1 a.2 < σ.rank b.1 b.2))
      (h₁ : e ∈ l) (h₂ : d ∈ l) : e = d := by
    induction l with
    | nil => simp at h₁
    | cons a l ih =>
      obtain ⟨ha,hl⟩ := List.pairwise_cons.mp h
      rcases List.mem_cons.mp h₁ with eq₁|hm₁ <;> rcases List.mem_cons.mp h₂ with eq₂|hm₂
      · exact eq₁.trans eq₂.symm
      · subst a
        exact (ne_of_lt (ha d hm₂) eq).elim
      · subst a
        exact (ne_of_lt (ha e hm₁) eq.symm).elim
      · exact ih hl hm₁ hm₂
  exact aux σ.output_ordered (List.mem_toFinset.mp he) (List.mem_toFinset.mp hd)

theorem total_pay : ∑ e ∈ σ.output.toFinset, pay σ S e ≤ ∑ f ∈ S, w f := by
  unfold pay
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases h : ∃ a ∈ σ.output.toFinset, joins σ a f
  · obtain ⟨a, ha, hj⟩ := h
    rw [Finset.sum_eq_single_of_mem a ha]
    · simp [hj]
    · intro b hb hne
      exact if_neg (fun h => hne (rank_inj σ hb ha (joining_rank σ h hj)))
  · push_neg at h
    rw [Finset.sum_eq_zero (fun a ha => if_neg (h a ha))]
    exact w_nn _

theorem price_bound : edgeCost σ.output ≤
    (∑ f ∈ S, w f) + ∑ e ∈ chords σ S, gap σ S e := by
  have hg : ∑ e ∈ chords σ S, gap σ S e = ∑ e ∈ σ.output.toFinset, gap σ S e := by
    unfold chords
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    split
    · rfl
    next h => exact le_antisymm (le_max_right _ _) (not_lt.mp h)
  rw [hg, show edgeCost σ.output = ∑ e ∈ σ.output.toFinset, w e from
    (List.sum_toFinset w σ.output_nodup).symm]
  refine le_trans ?_ (add_le_add_right (total_pay σ S) _)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => by
    linarith only [show w e - pay σ S e ≤ gap σ S e from le_max_left _ _]

theorem chord_acc {e : V × V} (h : e ∈ chords σ S) : Accepted σ.rank e.1 e.2 :=
  acc σ (Finset.mem_filter.mp h).1

theorem chord_gap {e : V × V} (h : e ∈ chords σ S) :
    gap σ S e = w e - pay σ S e := by
  have hg := (Finset.mem_filter.mp h).2
  unfold gap at *
  exact max_eq_left (le_of_not_gt fun hl => by rw [max_eq_right hl.le] at hg; exact lt_irrefl _ hg)

theorem outside {x y u : V} (ha : Accepted σ.rank x y)
    (hu : ¬ Before σ.rank (σ.rank x y) x u) : dist x y ≤ dist x u := by
  have ne : x ≠ u := fun h => hu (h ▸ Before.refl _ _ x)
  exact le_of_not_gt fun h => hu (Relation.ReflTransGen.single (σ.legal.earlier ne ha.ne h))

end OrdinalMST.Plane
end
