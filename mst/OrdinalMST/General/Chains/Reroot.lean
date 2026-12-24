import OrdinalMST.General.Chains.Projection
import Mathlib.Data.Fintype.Prod

/-!
# Orienting any comparison tree at a diameter endpoint

Reversing a single root edge changes which endpoint owns its cost.
Repeating this operation along the unique parent path preserves both
the unordered adjacency relation and total comparison cost.
-/

noncomputable section

namespace OrdinalMST.RootedTree

open scoped Classical

variable {V : Type*} (T : RootedTree V) {x : V}

/-- Adjacency of distinct vertices after forgetting the orientation. -/
def Adj (i j : V) : Prop := i ≠ j ∧ (T.parent i = j ∨ T.parent j = i)

/-- Make x the root by reversing its edge to the old root.
The depth certificate need not measure exact graph distance. -/
private def rotate (x : V) : RootedTree V where
  root := x
  parent i := if i = x ∨ i = T.root then x else T.parent i
  depth i := if i = x then 0 else T.depth i + 1
  fixed := if_pos (Or.inl rfl)
  down := by
    intro i hi
    rw [if_neg hi]
    split
    · rw [if_pos rfl]
      exact Nat.zero_lt_succ _
    · next h =>
        have he : i ≠ T.root := fun e => h (Or.inr e)
        split
        · exact Nat.zero_lt_succ _
        · exact Nat.succ_lt_succ (T.down he)

private theorem rotate_adj (hp : T.parent x = T.root) (i j : V) :
    (T.rotate x).Adj i j ↔ T.Adj i j := by
  have hr := T.fixed
  simp only [Adj, rotate]
  split_ifs <;> grind

variable [Fintype V] [PseudoMetricSpace V]

/-- Including the root in the sum changes nothing. -/
theorem weight_sum : (∑ i, T.weight i) = T.M := by
  have hr : T.weight T.root = 0 := by rw [weight, T.fixed, dist_self]
  rw [← Finset.sum_erase_add Finset.univ T.weight (Finset.mem_univ T.root), hr, add_zero]
  rfl

private theorem rotate_cost (hp : T.parent x = T.root) (hn : x ≠ T.root) :
    (T.rotate x).M = T.M := by
  have he (i : V) : (T.rotate x).weight i =
      T.weight i + (if i = T.root then T.weight x else 0) -
        (if i = x then T.weight x else 0) := by
    by_cases hi : i = x
    · subst i
      simp [weight, rotate, hn]
    by_cases hr : i = T.root
    · subst i
      simp [weight, rotate, hi, T.fixed, hp, dist_comm x T.root]
    · simp [weight, rotate, hi, hr]
  rw [← weight_sum, ← T.weight_sum]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

/-- Induct up the original tree, then reverse the path on the way back.
The stronger conclusion ensures deeper edges are still oriented as before. -/
private theorem orient (v : V) :
    ∃ S : RootedTree V, S.root = v ∧ S.M = T.M ∧
      (∀ i j, S.Adj i j ↔ T.Adj i j) ∧
      ∀ i, T.depth v < T.depth i → S.parent i = T.parent i := by
  by_cases hv : v = T.root
  · exact ⟨T, hv.symm, rfl, fun _ _ => Iff.rfl, fun _ _ => rfl⟩
  obtain ⟨S, hs, hm, ha, he⟩ := orient (T.parent v)
  have hd := T.down hv
  have hp : S.parent v = S.root := (he v hd).trans hs.symm
  have hn : v ≠ S.root := fun h => (ne_of_lt hd) (congrArg T.depth (h.trans hs).symm)
  refine ⟨S.rotate v, rfl, (S.rotate_cost hp hn).trans hm, ?_, ?_⟩
  · exact fun i j => (S.rotate_adj hp i j).trans (ha i j)
  · intro i hi
    have hiv : i ≠ v := fun e => (ne_of_lt hi) (congrArg T.depth e.symm)
    have hir : i ≠ S.root := fun e =>
      (ne_of_lt (hd.trans hi)) (congrArg T.depth (e.trans hs).symm)
    simp only [rotate, hiv, hir, or_self, if_false]
    exact he i (hd.trans hi)
termination_by T.depth v
decreasing_by exact T.down hv

/-- An arbitrary prescribed root is possible on exactly the same tree. -/
theorem reroot (x : V) :
    ∃ S : RootedTree V, S.root = x ∧ S.M = T.M ∧ ∀ i j, S.Adj i j ↔ T.Adj i j := by
  obtain ⟨S, hs, hm, ha, _⟩ := T.orient x
  exact ⟨S, hs, hm, ha⟩

/-- A diameter endpoint can be chosen before forming any comparison chains. -/
theorem diameter_orientation :
    ∃ (S : RootedTree V) (t : V), S.M = T.M ∧
      (∀ i j, S.Adj i j ↔ T.Adj i j) ∧ ∀ i j : V, dist i j ≤ dist S.root t := by
  have h : (Finset.univ : Finset (V × V)).Nonempty :=
    ⟨(T.root, T.root), Finset.mem_univ _⟩
  obtain ⟨⟨x, t⟩, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun p : V × V => dist p.1 p.2) h
  obtain ⟨S, hs, hm, ha⟩ := T.reroot x
  refine ⟨S, t, hm, ha, ?_⟩
  rw [hs]
  exact fun i j => hmax (i, j) (Finset.mem_univ _)

end OrdinalMST.RootedTree

end
