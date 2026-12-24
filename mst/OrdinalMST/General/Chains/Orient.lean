import OrdinalMST.General.Chains.Projection
import OrdinalMST.Core.Spanning

/-!
# From comparison edge lists to rooted trees

Choose shortest paths in the unweighted graph. Each nonroot vertex keeps
one predecessor exactly one level closer to the root. Different vertices
keep different edges, so this construction never increases cost.
-/

noncomputable section

namespace OrdinalMST

open scoped Classical

variable {V : Type*} {es : List (V × V)} {r i : V}

/-- A walk with a specified number of steps. -/
private inductive Steps (es : List (V × V)) (r : V) : V → ℕ → Prop where
  | start : Steps es r r 0
  | append {x y : V} {n : ℕ} : Steps es r x n →
      ((x,y) ∈ es ∨ (y,x) ∈ es) → Steps es r y (n+1)

private theorem steps_exist (h : EdgesReach es r i) : ∃ n, Steps es r i n := by
  induction h with
  | refl => exact ⟨0, .start⟩
  | tail _ he ih =>
    obtain ⟨n, hp⟩ := ih
    exact ⟨n+1, .append hp he⟩

private theorem Steps.previous {n : ℕ} (h : Steps es r i n) (hi : i ≠ r) :
    ∃ x m, Steps es r x m ∧ m < n ∧ ((x,i) ∈ es ∨ (i,x) ∈ es) := by
  cases h with
  | start => exact False.elim (hi rfl)
  | @append x _ m hp he => exact ⟨x, m, hp, Nat.lt_succ_self _, he⟩

/-- A rooted spanning subgraph, obtained without numerical distances. -/
theorem rooted_subgraph (r : V) (hc : ∀ i j, EdgesReach es i j) :
    ∃ T : RootedTree V, T.root = r ∧
      ∀ i, i ≠ T.root → ((T.parent i, i) ∈ es ∨ (i, T.parent i) ∈ es) := by
  let d (i : V) := Nat.find (steps_exist (hc r i))
  have hp (i : V) : ∃ x : V, (i = r → x = r) ∧
      (i ≠ r → d x < d i ∧ ((x,i) ∈ es ∨ (i,x) ∈ es)) := by
    by_cases hi : i = r
    · exact ⟨r, fun _ => rfl, fun h => False.elim (h hi)⟩
    have hs : Steps es r i (d i) := Nat.find_spec (steps_exist (hc r i))
    obtain ⟨x, m, hx, hm, he⟩ := hs.previous hi
    exact ⟨x, fun h => False.elim (hi h), fun _ =>
      ⟨(Nat.find_min' (steps_exist (hc r x)) hx).trans_lt hm, he⟩⟩
  let T : RootedTree V := {
    root := r
    parent := fun i => Classical.choose (hp i)
    depth := d
    fixed := (Classical.choose_spec (hp r)).1 rfl
    down := fun {i} hi => ((Classical.choose_spec (hp i)).2 hi).1 }
  exact ⟨T, rfl, fun i hi => ((Classical.choose_spec (hp i)).2 hi).2⟩

variable [PseudoMetricSpace V]

private theorem toFinset_cost (es : List (V × V)) :
    (∑ e ∈ es.toFinset, dist e.1 e.2) ≤ edgeCost es := by
  induction es with
  | nil => simp [edgeCost]
  | cons e es ih =>
    rw [List.toFinset_cons, show edgeCost (e :: es) = dist e.1 e.2 + edgeCost es by
      simp [edgeCost]]
    by_cases he : e ∈ es.toFinset
    · rw [Finset.insert_eq_of_mem he]
      exact ih.trans (le_add_of_nonneg_left dist_nonneg)
    · rw [Finset.sum_insert he]
      exact add_le_add_left ih _

variable [Fintype V]

/-- The nonroot vertices index a subset of the original oriented pairs
whose total cost is exactly the weight of the rooted tree. -/
theorem indexed_subgraph (r : V) (hc : ∀ i j, EdgesReach es i j) :
    ∃ (T : RootedTree V) (f : V → V × V), T.root = r ∧
      (∀ i ∈ T.sites, f i = (T.parent i, i) ∨ f i = (i, T.parent i)) ∧
      Set.InjOn f ↑T.sites ∧ T.sites.image f ⊆ es.toFinset ∧
      T.M = ∑ e ∈ T.sites.image f, dist e.1 e.2 := by
  obtain ⟨T, hr, he⟩ := rooted_subgraph r hc
  let f (i : V) := if (T.parent i, i) ∈ es then (T.parent i, i) else (i, T.parent i)
  have hform (i : V) : f i = (T.parent i, i) ∨ f i = (i, T.parent i) := by
    unfold f
    split <;> simp
  have hinj : Set.InjOn f ↑T.sites := by
    intro i hi j hj eq
    have hdi := T.down (T.mem_sites.mp hi)
    have hdj := T.down (T.mem_sites.mp hj)
    rcases hform i with h | h <;> rcases hform j with k | k <;>
      rw [h, k, Prod.mk.injEq] at eq
    · exact eq.2
    · rw [eq.1] at hdi
      rw [← eq.2] at hdj
      exact False.elim ((not_lt_of_ge hdi.le) hdj)
    · rw [← eq.1] at hdj
      rw [eq.2] at hdi
      exact False.elim ((not_lt_of_ge hdi.le) hdj)
    · exact eq.1
  refine ⟨T, f, hr, fun i _ => hform i, hinj, ?_, ?_⟩
  · intro e hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    apply List.mem_toFinset.mpr
    unfold f
    split
    · assumption
    · next h => exact (he i (T.mem_sites.mp hi)).resolve_left h
  · rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl ?_
    intro i _
    rcases hform i with h | h
    · rw [h]
      rfl
    · rw [h]
      exact dist_comm _ _

/-- Any connected list of pairs is a valid comparison, even when it has
cycles, repeated pairs or arbitrary edge orientations. -/
theorem orient_connected (r : V) (hc : ∀ i j, EdgesReach es i j) :
    ∃ T : RootedTree V, T.root = r ∧ T.M ≤ edgeCost es := by
  obtain ⟨T, f, hr, _, _, hsub, he⟩ := indexed_subgraph r hc
  refine ⟨T, hr, ?_⟩
  rw [he]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => dist_nonneg)).trans
    (toFinset_cost es)

omit [PseudoMetricSpace V] [Fintype V] in
private theorem rooted_reach (T : RootedTree V)
    (h : ∀ v, v ≠ T.root → ((T.parent v, v) ∈ es ∨ (v, T.parent v) ∈ es))
    (v : V) : EdgesReach es T.root v := by
  by_cases hv : v = T.root
  · subst v
    exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.tail (rooted_reach T h (T.parent v)) (h v hv)
termination_by T.depth v
decreasing_by exact T.down hv

/-- For a spanning tree the orientation uses every edge. A missing edge
would leave its endpoints connected even after it was deleted. -/
theorem IsSpanningTree.orient (h : IsSpanningTree es) (r : V) :
    ∃ (T : RootedTree V) (f : V → V × V), T.root = r ∧ T.M = edgeCost es ∧
      (∀ i ∈ T.sites, f i = (T.parent i, i) ∨ f i = (i, T.parent i)) ∧
      Set.InjOn f ↑T.sites ∧ T.sites.image f = es.toFinset := by
  obtain ⟨T, f, hr, hform, hinj, hsub, he⟩ := indexed_subgraph r h.connected
  have hall : T.sites.image f = es.toFinset := by
    apply Finset.Subset.antisymm hsub
    intro e hm
    by_contra hn
    let xs := es.filter (fun g => decide (g ≠ e))
    have hp (v : V) (hv : v ≠ T.root) : (T.parent v,v) ∈ xs ∨ (v,T.parent v) ∈ xs := by
      have hv' := T.mem_sites.mpr hv
      have he' := Finset.mem_image_of_mem f hv'
      have hne : f v ≠ e := fun eq => hn (eq ▸ he')
      have hx : f v ∈ xs :=
        List.mem_filter.mpr ⟨List.mem_toFinset.mp (hsub he'), decide_eq_true hne⟩
      rcases hform v hv' with hf | hf
      · exact Or.inl (hf ▸ hx)
      · exact Or.inr (hf ▸ hx)
    have hs : Symmetric (fun i j => (i,j) ∈ xs ∨ (j,i) ∈ xs) := fun _ _ h' => h'.symm
    exact h.bridges e (List.mem_toFinset.mp hm)
      (Relation.ReflTransGen.trans (Relation.ReflTransGen.symmetric hs (rooted_reach T hp e.1))
        (rooted_reach T hp e.2))
  refine ⟨T, f, hr, ?_, hform, hinj, hall⟩
  rw [he, hall]
  exact List.sum_toFinset (fun e => dist e.1 e.2) h.nodup

theorem IsSpanningTree.edge_count (h : IsSpanningTree es) (r : V) :
    es.length = Fintype.card V - 1 := by
  obtain ⟨T, f, _, _, _, hinj, hall⟩ := h.orient r
  rw [← List.toFinset_card_of_nodup h.nodup, ← hall, Finset.card_image_of_injOn hinj]
  exact Finset.card_erase_of_mem (Finset.mem_univ T.root)

theorem Scan.output_length (σ : Scan V) :
    σ.output.length = Fintype.card V - 1 := by
  by_cases h : Nonempty V
  · exact σ.spanning.edge_count (Classical.choice h)
  · letI : IsEmpty V := ⟨fun v => h ⟨v⟩⟩
    have he : σ.output = [] := List.eq_nil_iff_forall_not_mem.mpr fun e _ => isEmptyElim e.1
    simp [he]

end OrdinalMST

end
