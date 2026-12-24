import OrdinalMST.Core.Optimum

/-! # Comparing an MST with any connected finite set of edges -/
noncomputable section
namespace OrdinalMST
open scoped Classical
variable {V : Type*} {s : List (V × V)}

theorem back {i j : V} (h : EdgesReach s i j) : EdgesReach s j i :=
  Relation.ReflTransGen.symmetric (fun _ _ h => Or.symm h) h

theorem step {e : V × V} (h : e ∈ s) : EdgesReach s e.1 e.2 :=
  Relation.ReflTransGen.single (Or.inl h)

theorem replace {L : List (V × V)}
    (paths : ∀ e ∈ s, EdgesReach L e.1 e.2) {i j : V} (h : EdgesReach s i j) :
    EdgesReach L i j := by
  induction h with
  | refl => exact .refl
  | @tail a b _ he ih =>
    rcases he with he|he
    · exact ih.trans (paths _ he)
    · exact ih.trans (back (paths _ he))

variable [PseudoMetricSpace V]

def w (e : V × V) := dist e.1 e.2
theorem w_nn (e : V × V) : 0 ≤ w e := dist_nonneg

theorem mst_min (mst : IsMST s) (A : Finset (V × V))
    (hc : ∀ i j, EdgesReach A.toList i j) : edgeCost s ≤ ∑ e ∈ A, w e := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases ht : IsSpanningTree A.toList
    · have h := mst.2 _ ht
      have hw : ∑ e ∈ A.toList.toFinset, w e = edgeCost A.toList :=
        List.sum_toFinset w ht.nodup
      rw [Finset.toList_toFinset] at hw
      exact h.trans_eq hw.symm
    have ex : ∃ e ∈ A.toList, EdgesReach (A.toList.filter fun f => decide (f ≠ e)) e.1 e.2 := by
      by_contra! hm
      exact ht ⟨Finset.nodup_toList _, hc, hm⟩
    obtain ⟨e, he, hp⟩ := ex
    have he' := Finset.mem_toList.mp he
    refine le_trans (ih (A.erase e) (Finset.erase_ssubset he') ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun f _ _ => w_nn f))
    intro i j
    refine replace ?_ (hc i j)
    intro f hf
    by_cases h : f = e
    · subst f
      refine replace ?_ hp
      intro d hd
      obtain ⟨hm,hne⟩ := List.mem_filter.mp hd
      exact step (Finset.mem_toList.mpr (Finset.mem_erase.mpr
        ⟨of_decide_eq_true hne,Finset.mem_toList.mp hm⟩))
    · exact step (Finset.mem_toList.mpr (Finset.mem_erase.mpr ⟨h,Finset.mem_toList.mp hf⟩))

end OrdinalMST
end
