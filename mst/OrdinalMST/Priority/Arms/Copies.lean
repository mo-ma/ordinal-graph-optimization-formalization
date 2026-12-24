import OrdinalMST.Priority.Arms.Layout

/-! # From accepted representatives to actual costs

Sites can have arbitrary positive multiplicity. Witnesses for different
joins need not use the same copy of a shared site.
-/
noncomputable section
namespace OrdinalMST.Priority.Arms
open scoped Classical

variable {A V : Type} [PseudoMetricSpace V] {d : A → A → ℕ} {R : A → A → Prop}
  {S : Set A} {M G δ : ℝ} {U : Finset V} {σ : Scan V} {π : V → A}

def Hits (σ : Scan V) (U : Finset V) (π : V → A) (R : A → A → Prop) : Prop :=
  ∀ x y, R x y → ∃ i ∈ U, ∃ j ∈ U, π i = x ∧ π j = y ∧ Accepted σ.rank i j

theorem Layout.account (layout : Layout d R S M G) (zero : ∀ x, d x x = 0)
    (hδ : 0 < δ) (onto : ∀ x, ∃ i ∈ U, π i = x)
    (lo : ∀ i ∈ U, ∀ j ∈ U, (d (π i) (π j) : ℝ) ≤ dist i j)
    (hi : ∀ i ∈ U, ∀ j ∈ U, dist i j ≤ d (π i) (π j) + δ)
    (hits : Hits σ U π R) :
    let W := U.filter (fun i => π i ∈ S)
    Charged σ W G ∧ Budget W (M + (2 * W.card - 1 : ℝ) * δ) := by
  let F := fun s : Set A => U.filter fun i => π i ∈ s
  change Charged σ (F S) G ∧ Budget (F S) (M + (2 * (F S).card - 1 : ℝ) * δ)
  induction layout with
  | one x =>
    obtain ⟨i,hi',eq⟩ := onto x
    let W := F {x}
    have iw : i ∈ W := Finset.mem_filter.mpr ⟨hi',eq⟩
    let E := W.image fun j => (i,j)
    have path {j} (h : j ∈ W) : EdgesReach E.toList i j :=
      step (e := (i,j)) (Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨j,h,rfl⟩))
    refine ⟨⟨∅,Finset.empty_subset _,by simp,by simp⟩, E,
      fun j hj k hk => (back (path hj)).trans (path hk),?_⟩
    have cost (e) (he : e ∈ E) : w e ≤ δ := by
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨h,hx⟩ := Finset.mem_filter.mp hj
      have ej : π j = x := hx
      simpa [w,eq,ej,zero] using hi i hi' j h
    have card : E.card ≤ W.card := Finset.card_image_le
    have one : 1 ≤ W.card := Finset.card_pos.mpr ⟨i,iw⟩
    refine (E.sum_le_card_nsmul w δ cost).trans ?_
    rw [nsmul_eq_mul,zero_add]
    apply mul_le_mul_of_nonneg_right _ hδ.le
    have h1 : (1:ℝ) ≤ W.card := by exact_mod_cast one
    change (E.card : ℝ) ≤ 2 * W.card - 1
    linarith only [h1,show (E.card : ℝ) ≤ W.card from Nat.cast_le.mpr card]
  | @link S T M N G H a b u v _ _ dis ha hb hu hv e l r =>
    have eq : F (S ∪ T) = F S ∪ F T := by ext; simp [F,and_or_left]
    have separate : Disjoint (F S) (F T) :=
      Finset.disjoint_left.mpr fun _ i j =>
        Set.disjoint_left.mp dis (Finset.mem_filter.mp i).2 (Finset.mem_filter.mp j).2
    obtain ⟨i,hi',j,hj,iu,jv,ac⟩ := hits u v e
    obtain ⟨k,hk,ka⟩ := onto a
    obtain ⟨t,ht,tb⟩ := onto b
    have low := lo i hi' j hj
    have high := hi k hk t ht
    rw [iu,jv] at low
    rw [ka,tb] at high
    have mem {x} {s : Set A} {y} (h : x ∈ U) (eq : π x = y) (m : y ∈ s) : x ∈ F s :=
      Finset.mem_filter.mpr ⟨h,eq.symm ▸ m⟩
    rw [eq]
    refine ⟨(l.1.join r.1 separate (mem hi' iu hu) (mem hj jv hv) ac).mono
      (add_le_add_left low _), (l.2.join r.2 (mem hk ka ha) (mem ht tb hb)).mono ?_⟩
    rw [Finset.card_union_of_disjoint separate]
    push_cast
    linarith only [high]

end OrdinalMST.Priority.Arms
end
