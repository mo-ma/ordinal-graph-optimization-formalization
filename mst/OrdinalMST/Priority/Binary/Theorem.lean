import OrdinalMST.Priority.Binary.Recursion
import OrdinalMST.Priority.Instance

/-! # An unconditional fixed-priority lower bound approaching two

The metric may depend on the priority. The quantification over scans
is nonvacuous, and costs refer to the same Scan.output and IsMST used
in the upper bounds.
-/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical

variable {V : Type*} [Fintype V] {p : V → V → ℕ} {r : ℝ}

/-- For any n ≥ 2^(h+1), the ratio can exceed any nonnegative number
below 2(h+1)/(h+2). This includes n that are not powers of two. -/
theorem binary_bound (hp : Fixed p) (h : ℕ) (size : 2 ^ (h+1) ≤ Fintype.card V)
    (hr : 0 ≤ r) (target : r * (h + 2 : ℝ) < 2 * (h + 1 : ℝ)) : Hard p r := by
  obtain ⟨g,hg⟩ := binary hp h Finset.univ (by simpa [pow_succ'] using size)
  have gap : r * comparison h < gain h := by
    have t := mul_lt_mul_of_pos_right target (show 0 < (2:ℝ) ^ h by positivity)
    unfold comparison gain
    linarith only [t]
  apply hard_of_table (C := ((Finset.univ : Finset V).card : ℝ) + 2 ^ h - 1)
    hp hg.valid.toOn hr gap
  intro _ δ σ _ _ real run
  exact hg.costs σ real (by intro x y z _ _ hz; exact (hz (Finset.mem_univ _)).elim) run

/-- The priority order is quantified after the cardinality threshold. -/
theorem approaching_two (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin n → Fin n → ℕ, Fixed p → Hard p (2 - ε) := by
  let η := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  have h1 : η ≤ 1 := min_le_right _ _
  obtain ⟨h,hh⟩ := exists_nat_gt (2 / η)
  have h2 := (div_lt_iff₀ hη).mp hh
  refine ⟨2 ^ (h+1), ?_⟩
  intro n hn p hp
  have ht : (2 - η) * (h + 2 : ℝ) < 2 * (h + 1 : ℝ) := by linarith only [h2,hη]
  exact (binary_bound hp h (by simpa using hn) (by linarith only [h1]) ht).mono
    (sub_le_sub_left (min_le_left ε 1) _)

end OrdinalMST.Priority
end
