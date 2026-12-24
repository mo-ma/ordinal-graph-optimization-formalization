import OrdinalMST.Priority.Table
import Mathlib.Tactic.Positivity

/-! # Strict realization, with an explicit per-edge error

Count all ordered pairs of smaller key. The off-diagonal increments
lie in [δ/2, δ), so the perturbation itself satisfies the triangle
inequality, even for coincident points in the initial table.
-/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical

theorem realize {V : Type*} [Fintype V] {g : Table V} {L : ℕ} {p : V → V → ℕ}
    (hg : On g Finset.univ L) (hp : Fixed p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m : MetricSpace V, letI := m; Strict V ∧ Realizes g p Finset.univ δ := by
  let U := (Finset.univ : Finset (V × V))
  let pred := fun x y => U.filter fun e => key g p e.1 e.2 < key g p x y
  let c := δ / 2 / ((U.card : ℝ) + 1)
  have hc : 0 < c := by unfold c; positivity
  have eq : ((U.card : ℝ) + 1) * c = δ / 2 := mul_div_cancel₀ _ (by positivity)
  let t := fun x y => δ / 2 + (pred x y).card * c
  have lo (x y) : δ / 2 ≤ t x y := le_add_of_nonneg_right (by positivity)
  have hi (x y) : t x y < δ := by
    have h : ((pred x y).card : ℝ) ≤ U.card :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))
    unfold t
    linarith only [mul_le_mul_of_nonneg_right h hc.le, hc, eq]
  let D := fun x y => if x = y then (0 : ℝ) else g.d x y + t x y
  have pos {x y} (h : x ≠ y) : 0 < D x y := by
    simp only [D, if_neg h]
    exact add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) (lt_of_lt_of_le (by linarith) (lo x y))
  have comm (x y) : D x y = D y x := by
    have hd : g.d x y = g.d y x := hg.sym (Finset.mem_univ _) (Finset.mem_univ _)
    have ht : g.tag x y = g.tag y x := hg.tags (Finset.mem_univ _) (Finset.mem_univ _)
    have hk : key g p x y = key g p y x := by unfold key; rw [hd,ht,hp.symm x y]
    unfold D t pred
    rw [hd,hk,eq_comm (a := x)]
  have zero (x) : D x x = 0 := by simp [D]
  have tri (x y z) : D x z ≤ D x y + D y z := by
    by_cases h : x = y
    · subst y; simp [zero]
    by_cases k : y = z
    · subst y; simp [zero]
    by_cases l : x = z
    · rw [l, zero]
      exact (add_pos (pos (l ▸ h)) (pos k)).le
    have hd : (g.d x z : ℝ) ≤ (g.d x y : ℝ) + g.d y z := by
      exact_mod_cast hg.tri (Finset.mem_univ x) (Finset.mem_univ y) (Finset.mem_univ z)
    simp only [D, if_neg h, if_neg k, if_neg l]
    linarith only [hd,hi x z,lo x y,lo y z]
  letI m : MetricSpace V := {
    dist := D
    dist_self := zero
    dist_comm := comm
    dist_triangle := tri
    eq_of_dist_eq_zero := fun {x y} e => by
      by_contra hn
      exact (pos hn).ne' e }
  have mono {x y u v} (a : x ≠ y) (b : u ≠ v) (lt : key g p x y < key g p u v) :
      dist x y < dist u v := by
    have hd : g.d x y ≤ g.d u v := by
      rcases Prod.Lex.lt_iff.mp lt with h|h
      · exact le_of_lt h
      · exact le_of_eq h.1
    have sub : pred x y ⊆ pred u v :=
      fun e he => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp he).2).trans lt⟩
    have ss : pred x y ⊂ pred u v := (Finset.ssubset_iff_of_subset sub).mpr
      ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt⟩,
        fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
    change D x y < D u v
    simp only [D, if_neg a, if_neg b]
    exact add_lt_add_of_le_of_lt (Nat.cast_le.mpr hd) (add_lt_add_left
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Finset.card_lt_card ss)) hc) _)
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · intro a b x y ha hx he
    rcases lt_trichotomy (key g p a b) (key g p x y) with h|h|h
    · exact ((mono ha hx h).ne he).elim
    · exact key_injective hp ha hx h
    · exact ((mono hx ha h).ne he.symm).elim
  · intro x y hx hy
    change _ ≤ D x y
    by_cases h : x = y
    · subst y; simp [zero, hg.zero hx]
    simp only [D, if_neg h]
    exact le_add_of_nonneg_right ((half_pos hδ).le.trans (lo x y))
  · intro x y hx hy
    change D x y ≤ _
    by_cases h : x = y
    · subst y; rw [zero]; positivity
    simp only [D, if_neg h]
    exact add_le_add_left (hi x y).le _
  · intro x y z _ _ _ a b
    exact mono a b

end OrdinalMST.Priority
end
