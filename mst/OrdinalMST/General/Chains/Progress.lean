import OrdinalMST.General.Chains.Projection

/-!
# Chain progress and terminal markers

A nonterminal occurrence has exactly one successor on its chain. This
makes the sum of signed changes in distance from the top telescope, even
when traversal of a chain sometimes moves back towards the top.
-/

noncomputable section

namespace OrdinalMST.RootedTree

open scoped Classical

variable {V : Type*} (T : RootedTree V) {x y z v i j h : V}

/-- Any two ancestors of a single site are comparable. -/
theorem ancestors_compare (hy : T.Below x y) (hz : T.Below x z) :
    T.Below y z ∨ T.Below z y := by
  induction hy using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl hz
  | @head a b hab hby ih =>
    rcases Relation.ReflTransGen.cases_head hz with rfl | ⟨c, hac, hcz⟩
    · exact Or.inr (Relation.ReflTransGen.head hab hby)
    · have e : b = c := Eq.trans (Eq.symm hab) hac
      rw [← e] at hcz
      exact ih hcz

private theorem sibling_eq (hy : y ≠ T.root) (hp : T.parent x = T.parent y)
    (hb : T.Below x y) : x = y := by
  rcases Relation.ReflTransGen.cases_head hb with e | ⟨z, hxz, hzy⟩
  · exact e
  · change T.parent x = z at hxz
    subst z
    rw [hp] at hzy
    exact False.elim ((not_le_of_gt (T.down hy)) (T.below_depth hzy))

variable [Fintype V] [PseudoMetricSpace V]

theorem successor_spec (hi : i ∈ T.successors v) :
    i ≠ T.root ∧ T.parent i = v ∧ T.owner i = T.owner v := by
  obtain ⟨him, hp⟩ := Finset.mem_filter.mp hi
  have hn := T.mem_sites.mp (Finset.mem_filter.mp him).1
  exact ⟨hn, hp, (T.interior_parent him).2.symm.trans (congrArg T.owner hp)⟩

theorem successor_unique (hi : i ∈ T.successors v) (hj : j ∈ T.successors v) : i = j := by
  obtain ⟨hin, hip, hio⟩ := T.successor_spec hi
  obtain ⟨hjn, hjp, hjo⟩ := T.successor_spec hj
  have hbi := (T.owner_spec i hin).2.2
  have hbj := (T.owner_spec j hjn).2.2
  rw [hio] at hbi
  rw [hjo] at hbj
  rcases T.ancestors_compare hbi hbj with hb | hb
  · exact T.sibling_eq hjn (hip.trans hjp.symm) hb
  · exact (T.sibling_eq hin (hjp.trans hip.symm) hb).symm

theorem successors_tip (ht : T.tip (T.owner v) = v) : T.successors v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨hin, hip, hio⟩ := T.successor_spec hi
  have hbi := (T.owner_spec i hin).2.2
  rw [hio, ht, ← hip] at hbi
  exact (not_le_of_gt (T.down hin)) (T.below_depth hbi)

theorem successors_single (hv : v ∈ T.sites) (ht : T.tip (T.owner v) ≠ v) :
    ∃ i, T.successors v = {i} ∧ T.parent i = v ∧ T.owner i = T.owner v := by
  have hn := T.mem_sites.mp hv
  obtain ⟨_, hb, htip⟩ := T.owner_spec v hn
  rcases Relation.ReflTransGen.cases_tail htip with he | ⟨i, hi, hp⟩
  · exact False.elim (ht he.symm)
  · change T.parent i = v at hp
    have hin : i ≠ T.root := fun e => hn (by rw [← hp, e, T.fixed])
    have ho : T.owner i = T.owner v := by
      rw [T.owner_rule hin, hp, if_pos ⟨hn, hi⟩]
    have hnh : ¬ T.IsHead i := by
      intro hh
      have he := ho.symm.trans hh.2
      apply (not_le_of_gt (T.down hin))
      rw [hp, ← he]
      exact T.below_depth hb
    have him : i ∈ T.successors v :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨T.mem_sites.mpr hin, hnh⟩, hp⟩
    refine ⟨i, ?_, hp, ho⟩
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun hj => T.successor_unique hj him, fun e => e.symm ▸ him⟩

theorem bottom_spec (hh : h ∈ T.bottoms v) : T.owner v = h ∧ T.tip h = v := by
  obtain ⟨hm, he⟩ := Finset.mem_filter.mp hh
  exact ⟨(congrArg T.owner he.symm).trans (T.owner_tip (T.mem_heads.mp hm)), he⟩

theorem bottoms_tip (hv : v ∈ T.sites) (ht : T.tip (T.owner v) = v) :
    T.bottoms v = {T.owner v} := by
  ext h
  rw [Finset.mem_singleton]
  refine ⟨fun hh => (T.bottom_spec hh).1.symm, ?_⟩
  rintro rfl
  exact Finset.mem_filter.mpr
    ⟨T.mem_heads.mpr (T.owner_spec v (T.mem_sites.mp hv)).1, ht⟩

theorem bottoms_empty (ht : T.tip (T.owner v) ≠ v) : T.bottoms v = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro h hh
  obtain ⟨ho, he⟩ := T.bottom_spec hh
  exact ht ((congrArg T.tip ho).trans he)

/-- The right end of a singleton at the bottom is the virtual half chord. -/
theorem right_tip (hv : v ∈ T.sites) (ht : T.tip (T.owner v) = v) :
    T.right v = T.chord (T.owner v) / 2 := by
  simp [right, T.successors_tip ht, T.bottoms_tip hv ht]

/-- Every other right end is exactly the step to the next occurrence. -/
theorem right_step (hv : v ∈ T.sites) (ht : T.tip (T.owner v) ≠ v) :
    ∃ i, T.parent i = v ∧ T.owner i = T.owner v ∧ T.right v = T.weight i := by
  obtain ⟨i, hi, hp, ho⟩ := T.successors_single hv ht
  exact ⟨i, hp, ho, by simp [right, hi, T.bottoms_empty ht]⟩

/-- Each chord contributes at exactly one bottom site. -/
theorem mark_sum :
    (∑ v ∈ T.sites, if T.tip (T.owner v) = v then dist (T.top v) v else 0) = T.B := by
  have hb : (∑ v ∈ T.sites, ∑ h ∈ T.bottoms v, T.chord h) = T.B :=
    Finset.sum_fiberwise_of_maps_to (s := T.heads) (g := T.tip)
      (fun _ hi => T.tip_mem hi) T.chord
  rw [← hb]
  refine Finset.sum_congr rfl ?_
  intro v hv
  by_cases ht : T.tip (T.owner v) = v
  · rw [if_pos ht, T.bottoms_tip hv ht, Finset.sum_singleton]
    unfold chord top
    rw [ht]
  · rw [if_neg ht, T.bottoms_empty ht, Finset.sum_empty]

private theorem parent_sum (f : V → ℝ) :
    (∑ i ∈ T.interior, f (T.parent i)) =
      ∑ v ∈ T.sites, if T.tip (T.owner v) = v then 0 else f v := by
  have he : (∑ v ∈ T.sites, ∑ i ∈ T.successors v, f v) =
      ∑ i ∈ T.interior, f (T.parent i) :=
    Finset.sum_fiberwise_of_maps_to' (s := T.interior) (g := T.parent)
      (fun _ hi => (T.interior_parent hi).1) f
  rw [← he]
  refine Finset.sum_congr rfl ?_
  intro v hv
  by_cases ht : T.tip (T.owner v) = v
  · rw [if_pos ht, T.successors_tip ht, Finset.sum_empty]
  · obtain ⟨i, hi, _, _⟩ := T.successors_single hv ht
    rw [if_neg ht, hi, Finset.sum_singleton]

/-- Signed progress toward the terminal distances telescopes over all chains. -/
theorem progress_sum :
    (∑ v ∈ T.sites, (dist (T.top v) v - dist (T.top v) (T.parent v))) = T.B := by
  let f (v : V) := dist (T.top v) v
  have hp : (∑ v ∈ T.sites, dist (T.top v) (T.parent v)) =
      ∑ v ∈ T.interior, f (T.parent v) := by
    rw [interior, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro i hi
    by_cases hh : T.IsHead i
    · rw [if_neg (not_not.mpr hh), top, hh.2, dist_self]
    · have he := (T.interior_parent (Finset.mem_filter.mpr ⟨hi, hh⟩ : i ∈ T.interior)).2
      rw [if_pos hh]
      exact congrArg (fun h => dist (T.parent h) (T.parent i)) he.symm
  rw [Finset.sum_sub_distrib, hp, T.parent_sum f, ← Finset.sum_sub_distrib, ← T.mark_sum]
  refine Finset.sum_congr rfl ?_
  intro v _
  by_cases ht : T.tip (T.owner v) = v <;> simp [ht, f]

end OrdinalMST.RootedTree

end
