import OrdinalMST.Core.Model

/-!
# Induction on the output of an ordinal scan

The rank values need not be consecutive. The unprocessed suffix contains
every distinct pair at or above the current threshold in one orientation.
Consequently no component can change in the gap preceding the suffix head.
-/

namespace OrdinalMST.Scan

open scoped Classical

variable {V : Type*} [PseudoMetricSpace V] (σ : Scan V)

/-- If every off-diagonal pair with rank below q already has rank below p,
the two thresholds induce the same component relation. -/
theorem before_gap {p q : ℕ} (hpq : p ≤ q)
    (gap : ∀ i j, i ≠ j → σ.rank i j < q → σ.rank i j < p) :
    Before σ.rank q = Before σ.rank p := by
  funext x y
  apply propext
  refine ⟨?_, fun h => h.mono hpq⟩
  unfold Before
  apply Relation.reflTransGen_closed
  intro i j hij
  by_cases he : i = j
  · subst j
    exact .refl
  · exact Relation.ReflTransGen.single (gap i j he hij)

/-- It suffices to prove an invariant for the discrete partition and to
preserve it when appending an accepted pair. The processed edge list in
the invariant contains only accepted pairs, in scan order. -/
theorem fold_output
    (Inv : (V → V → Prop) → List (V × V) → Prop)
    (start : Inv Eq [])
    (step : ∀ {x y : V} {es : List (V × V)}, Accepted σ.rank x y →
      Inv (Before σ.rank (σ.rank x y)) es →
      Inv (Before σ.rank (σ.rank x y + 1)) (es ++ [(x,y)])) :
    Inv (fun _ _ => True) σ.output := by
  let accept := fun e : V × V => decide (Accepted σ.rank e.1 e.2)
  have scan (l : List (V × V)) (p : ℕ) (es : List (V × V))
      (sorted : l.Pairwise (fun e f => σ.rank e.1 e.2 < σ.rank f.1 f.2))
      (proper : ∀ e ∈ l, e.1 ≠ e.2)
      (lower : ∀ e ∈ l, p ≤ σ.rank e.1 e.2)
      (full : ∀ i j, i ≠ j → p ≤ σ.rank i j → (i,j) ∈ l ∨ (j,i) ∈ l)
      (state : Inv (Before σ.rank p) es) :
      Inv (fun _ _ => True) (es ++ l.filter accept) := by
    induction l generalizing p es with
    | nil =>
      have done : Before σ.rank p = fun _ _ => True := by
        funext i j
        apply propext
        refine iff_true_intro ?_
        by_cases he : i = j
        · subst j
          exact Before.refl _ _ _
        · have hr : σ.rank i j < p := by
            by_contra hn
            simpa using full i j he (not_lt.mp hn)
          exact Relation.ReflTransGen.single hr
      rw [done] at state
      simpa using state
    | cons e l ih =>
      obtain ⟨x,y⟩ := e
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp sorted
      have hxy : x ≠ y := proper _ List.mem_cons_self
      have hp : p ≤ σ.rank x y := lower _ List.mem_cons_self
      have minimum (e : V × V) (h : e ∈ (x,y)::l) : σ.rank x y ≤ σ.rank e.1 e.2 := by
        rcases List.mem_cons.mp h with rfl | he
        · exact le_rfl
        · exact (first _ he).le
      have gap : Before σ.rank (σ.rank x y) = Before σ.rank p := by
        apply σ.before_gap hp
        intro i j hne hij
        by_contra hn
        rcases full i j hne (not_lt.mp hn) with h | h
        · exact (not_le.mpr hij) (minimum (i,j) h)
        · exact (not_le.mpr hij) ((minimum (j,i) h).trans_eq (σ.legal.symm j i))
      rw [← gap] at state
      have proper' : ∀ e ∈ l, e.1 ≠ e.2 := fun e he => proper e (List.mem_cons_of_mem _ he)
      have lower' : ∀ e ∈ l, σ.rank x y + 1 ≤ σ.rank e.1 e.2 := first
      have full' : ∀ i j, i ≠ j → σ.rank x y + 1 ≤ σ.rank i j → (i,j) ∈ l ∨ (j,i) ∈ l := by
        intro i j hne hij
        have hlt : σ.rank x y < σ.rank i j := hij
        rcases full i j hne (hp.trans hlt.le) with h | h
        · rcases List.mem_cons.mp h with eq | he
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
            exact (lt_irrefl _ hlt).elim
          · exact Or.inl he
        · rcases List.mem_cons.mp h with eq | he
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
            exact (ne_of_lt hlt (σ.legal.symm _ _)).elim
          · exact Or.inr he
      by_cases acc : Accepted σ.rank x y
      · have yes : accept (x,y) = true := decide_eq_true acc
        rw [List.filter_cons_of_pos yes]
        simpa only [List.append_assoc, List.singleton_append] using
          ih _ _ tail proper' lower' full' (step acc state)
      · have no : accept (x,y) = false := decide_eq_false acc
        have unchanged : Before σ.rank (σ.rank x y + 1) = Before σ.rank (σ.rank x y) := by
          funext i j
          exact propext (rejected_no_change σ.legal σ.distinct hxy acc i j)
        rw [List.filter_cons_of_neg (by simp [no])]
        apply ih _ _ tail proper' lower' full'
        rwa [unchanged]
  have init : Before σ.rank 0 = Eq := by
    funext i j
    exact propext before_zero_iff
  have h := scan σ.pairs 0 [] σ.ordered σ.noLoops (fun _ _ => Nat.zero_le _)
    (fun i j hne _ => σ.full i j hne) (by rwa [init])
  simpa only [List.nil_append, accept, output] using h

end OrdinalMST.Scan
