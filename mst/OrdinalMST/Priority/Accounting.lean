import OrdinalMST.Core.Comparison

/-! # Costs of disjoint blocks

Output charges are for actual edges of the scan, in whatever orientation
the scan uses. An upper certificate is any connected set of edges.
-/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical
variable {V : Type*} [PseudoMetricSpace V] {A B : Finset V}
  {σ : Scan V} {c d : ℝ} {x y : V}

def Charged (σ : Scan V) (S : Finset V) (c : ℝ) : Prop :=
  ∃ E : Finset (V × V), E ⊆ σ.output.toFinset ∧
    (∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S) ∧ c ≤ ∑ e ∈ E, w e

def Budget (S : Finset V) (c : ℝ) : Prop :=
  ∃ E : Finset (V × V), (∀ i ∈ S, ∀ j ∈ S, EdgesReach E.toList i j) ∧
    (∑ e ∈ E, w e) ≤ c

theorem Charged.mono (h : Charged σ A d) (le : c ≤ d) : Charged σ A c := by
  obtain ⟨E,a,b,t⟩ := h
  exact ⟨E,a,b,le.trans t⟩

theorem Budget.mono (h : Budget A c) (le : c ≤ d) : Budget A d := by
  obtain ⟨E,a,t⟩ := h
  exact ⟨E,a,t.trans le⟩

theorem output_edge (ac : Accepted σ.rank x y) :
    ∃ e ∈ σ.output, (e = (x,y) ∨ e = (y,x)) ∧ w e = dist x y := by
  have ne : x ≠ y := by rintro rfl; exact ac (Before.refl _ _ _)
  rcases σ.full x y ne with h|h
  · exact ⟨(x,y),List.mem_filter.mpr ⟨h,decide_eq_true ac⟩,.inl rfl,rfl⟩
  · exact ⟨(y,x),List.mem_filter.mpr ⟨h,decide_eq_true (ac.symm σ.legal)⟩,
      .inr rfl,dist_comm _ _⟩

theorem single_charge (ac : Accepted σ.rank x y) (hx : x ∈ A) (hy : y ∈ A) :
    Charged σ A (dist x y) := by
  obtain ⟨e,he,hor,hw⟩ := output_edge ac
  refine ⟨{e}, Finset.singleton_subset_iff.mpr (List.mem_toFinset.mpr he), ?_, by simp [hw]⟩
  intro f hf
  rw [Finset.mem_singleton.mp hf]
  rcases hor with rfl|rfl <;> simp [hx,hy]

theorem Charged.join (ca : Charged σ A c) (cb : Charged σ B d) (dis : Disjoint A B)
    (hx : x ∈ A) (hy : y ∈ B) (ac : Accepted σ.rank x y) :
    Charged σ (A ∪ B) (c + d + dist x y) := by
  obtain ⟨E,es,ea,ce⟩ := ca
  obtain ⟨F,fs,fb,cf⟩ := cb
  obtain ⟨e,he,hor,hw⟩ := output_edge ac
  have ef : Disjoint E F := Finset.disjoint_left.mpr fun f h k =>
    Finset.disjoint_left.mp dis (ea f h).1 (fb f k).1
  have ne : e ∉ E ∪ F := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · have h' := ea _ h
      apply Finset.disjoint_right.mp dis hy
      rcases hor with rfl|rfl
      · exact h'.2
      · exact h'.1
    · have h' := fb _ h
      apply Finset.disjoint_left.mp dis hx
      rcases hor with rfl|rfl
      · exact h'.1
      · exact h'.2
  refine ⟨insert e (E ∪ F), Finset.insert_subset (List.mem_toFinset.mpr he)
    (Finset.union_subset es fs), ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl|h
    · rcases hor with rfl|rfl <;> simp [hx,hy]
    rcases Finset.mem_union.mp h with h|h
    · exact (ea _ h).imp (Finset.mem_union_left _) (Finset.mem_union_left _)
    · exact (fb _ h).imp (Finset.mem_union_right _) (Finset.mem_union_right _)
  · rw [Finset.sum_insert ne, Finset.sum_union ef, hw]
    linarith

private theorem union_cost (E F : Finset (V × V)) :
    ∑ e ∈ E ∪ F, w e ≤ (∑ e ∈ E, w e) + ∑ e ∈ F, w e := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun e _ => w_nn e)

theorem Budget.join (ca : Budget A c) (cb : Budget B d) (hx : x ∈ A) (hy : y ∈ B) :
    Budget (A ∪ B) (c + d + dist x y) := by
  obtain ⟨E,ea,ce⟩ := ca
  obtain ⟨F,fb,cf⟩ := cb
  let T := (E ∪ F) ∪ {(x,y)}
  have bridge : EdgesReach T.toList x y := step (e := (x,y)) (by simp [T])
  have toX (i) (hi : i ∈ A ∪ B) : EdgesReach T.toList i x := by
    rcases Finset.mem_union.mp hi with h|h
    · apply replace _ (ea i h x hx)
      intro e he
      exact step (by simp [T, Finset.mem_toList.mp he])
    · refine Relation.ReflTransGen.trans (replace ?_ (fb i h y hy)) (back bridge)
      intro e he
      exact step (by simp [T, Finset.mem_toList.mp he])
  refine ⟨T, fun i hi k hk => (toX i hi).trans (back (toX k hk)), ?_⟩
  refine (union_cost _ _).trans (add_le_add ((union_cost _ _).trans (add_le_add ce cf)) ?_)
  simp [w]

theorem Charged.output (h : Charged σ A c) : c ≤ edgeCost σ.output := by
  obtain ⟨E,he,_,cost⟩ := h
  exact cost.trans ((Finset.sum_le_sum_of_subset_of_nonneg he
    (fun e _ _ => w_nn e)).trans_eq (List.sum_toFinset w σ.spanning.nodup))

theorem Budget.optimum [Fintype V] {s : List (V × V)}
    (h : Budget (Finset.univ : Finset V) c) (mst : IsMST s) : edgeCost s ≤ c := by
  obtain ⟨E,hE,le⟩ := h
  exact (mst_min mst E (fun i j => hE i (Finset.mem_univ _) j (Finset.mem_univ _))).trans le

end OrdinalMST.Priority
end
