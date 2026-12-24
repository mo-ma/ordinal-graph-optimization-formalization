import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Real.Archimedean

/-! # Cost calculation for the five-arm construction

The two coordinates are comparison cost and excess over twice that
cost. This module deals only with numerical recurrences. It makes
no assumption about the existence of a metric realizing them.
-/
noncomputable section
namespace OrdinalMST.Priority.Arms

structure Cost where
  M : ℝ
  Z : ℝ

def selected (b : Cost) := 2 * b.M + b.Z

def seed : ℕ → Cost
  | 0 => ⟨1,-1⟩
  | h+1 => let b := seed h
           ⟨(3*b.M+2)/4, 3*b.Z/4⟩

/-- The cheap join costs 1/2, the expensive join costs 1. -/
def third (e b : Cost) : Cost := ⟨e.M + b.M / 2 + 1/2, e.Z + b.Z / 2⟩

/-- Ten unit links and four unit bridges versus ten double and four
triple charges. Normalize by the new diameter 12. -/
def assemble (e b : Cost) : Cost :=
  ⟨(5 * (2*b.M + (third e b).M) + 10 + 4) / 12,
    (5 * (2*b.Z + (third e b).Z) + 4) / 12⟩

def block (h : ℕ) : ℕ → Cost
  | 0 => seed h
  | j+1 => assemble (seed h) (block h j)

theorem charge_assembly (e b : Cost) :
    12 * selected (assemble e b) =
      5 * (2 * selected b + selected e + selected b / 2 + 1) + 10 * 2 + 4 * 3 := by
  unfold selected assemble third; dsimp; ring

def deficit (h : ℕ) : ℝ := (3/4 : ℝ) ^ h
def growth (j : ℕ) : ℝ := (25/24 : ℝ) ^ j

theorem seed_cost (h : ℕ) :
    (seed h).M = 2 - deficit h ∧ (seed h).Z = -deficit h := by
  induction h with
  | zero => norm_num [seed,deficit]
  | succ h ih =>
    rw [seed]
    dsimp only
    rw [ih.1,ih.2]
    unfold deficit
    rw [pow_succ]
    constructor <;> ring

theorem block_cost (h j : ℕ) :
    (block h j).M = growth j * (55 - 11 * deficit h) - 53 + 10 * deficit h ∧
    (block h j).Z = growth j * (8 - 11 * deficit h) - 8 + 10 * deficit h := by
  obtain ⟨m,z⟩ := seed_cost h
  induction j with
  | zero =>
    rw [block, m, z]
    unfold growth
    rw [pow_zero]
    constructor <;> ring
  | succ j ih =>
    rw [block]
    simp only [assemble,third,ih.1,ih.2,m,z,growth,pow_succ]
    constructor <;> ring

/-- A uniform strict gap, even charging the comparison tree an extra
unit for padding and crediting the returned tree nothing for it. -/
theorem gap (ε : ℝ) (hε : 0 < ε) :
    ∃ h j : ℕ, 1 ≤ h ∧
      (118/55 - ε) * ((block h j).M + 1) < selected (block h j) := by
  obtain ⟨h,hh⟩ := exists_pow_lt_of_lt_one (lt_min hε zero_lt_one)
    (show (3/4 : ℝ) < 1 by norm_num)
  have dh : 0 < deficit h := by unfold deficit; positivity
  obtain ⟨he,h1⟩ : deficit h < ε ∧ deficit h < 1 := lt_min_iff.mp hh
  have hn : 1 ≤ h := by
    by_contra! hz
    have eq : h = 0 := by omega
    simp [deficit,eq] at h1
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2 + 2 / ε) (show (1:ℝ) < 25/24 by norm_num)
  have tj : 0 < growth j := by unfold growth; positivity
  have large : 2 < (growth j - 2) * ε := (div_lt_iff₀ hε).mp
    (by unfold growth; linarith only [hj])
  obtain ⟨m,z⟩ := block_cost h j
  refine ⟨h,j,hn,?_⟩
  unfold selected
  rw [m,z]
  have a := mul_lt_mul_of_pos_left he tj
  have b := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 tj) hε
  have c := mul_pos dh hε
  linarith only [a,b,c,large,hε,dh]

end OrdinalMST.Priority.Arms
end
