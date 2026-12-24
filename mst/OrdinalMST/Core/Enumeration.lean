import OrdinalMST.Core.Model

/-!
# Enumerating a common ordinal ranking

Scan natural rank values in increasing order. A nonempty off-diagonal
rank class contributes a single oriented representative. Empty classes
contribute nothing, so no assumption that the ranks are consecutive
is required. The list is constructed before choosing a compatible metric.
-/

namespace OrdinalMST

variable {V : Type*}

/-- Every prefix of the ranks can be realized by a list of oriented
pairs. The membership equivalence refers to both orientations. -/
theorem enumerate_below (rank : V → V → ℕ) (hs : ∀ x y, rank x y = rank y x)
    (hd : DistinctRanks rank) (n : ℕ) :
    ∃ pairs : List (V × V),
      (∀ e ∈ pairs, e.1 ≠ e.2) ∧
      (∀ x y : V, x ≠ y → ((x,y) ∈ pairs ∨ (y,x) ∈ pairs ↔ rank x y < n)) ∧
      pairs.Pairwise (fun e f => rank e.1 e.2 < rank f.1 f.2) := by
  classical
  induction n with
  | zero => exact ⟨[], by simp⟩
  | succ n ih =>
    obtain ⟨ps, hloop, hmem, hsorted⟩ := ih
    by_cases hn : ∃ i j : V, i ≠ j ∧ rank i j = n
    · obtain ⟨i, j, hij, he⟩ := hn
      refine ⟨ps ++ [(i,j)], ?_, ?_, ?_⟩
      · intro e hm
        rcases List.mem_append.mp hm with h | h
        · exact hloop e h
        · rw [List.mem_singleton.mp h]
          exact hij
      · intro x y hxy
        constructor
        · intro h
          rcases h with h | h
          · rcases List.mem_append.mp h with h | h
            · exact Nat.lt_succ_of_lt ((hmem x y hxy).mp (.inl h))
            · have h' := congrArg (fun e : V × V => rank e.1 e.2) (List.mem_singleton.mp h)
              exact Nat.lt_succ_of_le (h'.trans he).le
          · rcases List.mem_append.mp h with h | h
            · exact Nat.lt_succ_of_lt ((hmem x y hxy).mp (.inr h))
            · have h' := congrArg (fun e : V × V => rank e.1 e.2) (List.mem_singleton.mp h)
              exact Nat.lt_succ_of_le ((hs x y).trans (h'.trans he)).le
        · intro h
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with ht | ht
          · exact ((hmem x y hxy).mpr ht).imp
              (fun h => List.mem_append.mpr (.inl h)) (fun h => List.mem_append.mpr (.inl h))
          · rcases hd hxy hij (ht.trans he.symm) with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · left
              exact List.mem_append.mpr (.inr (by simp [hx,hy]))
            · right
              exact List.mem_append.mpr (.inr (by simp [hx,hy]))
      · refine List.pairwise_append.mpr ⟨hsorted, by simp, ?_⟩
        intro e he' f hf
        rw [List.mem_singleton.mp hf]
        change rank e.1 e.2 < rank i j
        rw [he]
        exact (hmem e.1 e.2 (hloop e he')).mp (.inl he')
    · refine ⟨ps, hloop, ?_, hsorted⟩
      intro x y hxy
      rw [hmem x y hxy]
      refine ⟨Nat.lt_succ_of_lt, ?_⟩
      intro h
      exact lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun e => hn ⟨x, y, hxy, e⟩)

/-- Enumerate all unordered pairs once in increasing rank order. The
same orientation choices work for every compatible pseudometric. -/
theorem enumerate_pairs [Fintype V] (rank : V → V → ℕ)
    (hs : ∀ x y, rank x y = rank y x) (hd : DistinctRanks rank) :
    ∃ pairs : List (V × V), (∀ e ∈ pairs, e.1 ≠ e.2) ∧
      (∀ x y : V, x ≠ y → (x,y) ∈ pairs ∨ (y,x) ∈ pairs) ∧
      pairs.Pairwise (fun e f => rank e.1 e.2 < rank f.1 f.2) := by
  let weight := fun e : V × V => rank e.1 e.2
  let n := (Finset.univ : Finset (V × V)).sup weight
  obtain ⟨ps, hloop, hmem, hsorted⟩ := enumerate_below rank hs hd (n+1)
  refine ⟨ps, hloop, ?_, hsorted⟩
  intro x y hxy
  apply (hmem x y hxy).mpr
  exact Nat.lt_succ_of_le (Finset.le_sup (f := weight) (Finset.mem_univ (x,y)))

end OrdinalMST
