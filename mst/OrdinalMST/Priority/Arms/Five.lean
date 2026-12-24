import OrdinalMST.Priority.Arms.Line

/-! # The two rows of bridges between five arms

Use the smaller of the two port routes for different arms. A switch
from one row to the other at an intermediate arm costs at least 4L,
so the explicit formula satisfies the triangle inequality.
-/
namespace OrdinalMST.Priority.Arms
variable {A : Type} {L : ℕ} (P : Piece A (4 * L))

def gapCost (L : ℕ) (i j : Fin 5) :=
  (i.val * L - j.val * L) + (j.val * L - i.val * L)

theorem gap_bound (L : ℕ) (i j : Fin 5) : gapCost L i j ≤ 4*L := by
  have := Nat.mul_le_mul_right L (show i.val ≤ 4 by omega)
  have := Nat.mul_le_mul_right L (show j.val ≤ 4 by omega)
  unfold gapCost; omega

theorem gap_pos (L : ℕ) {i j : Fin 5} (h : i ≠ j) : L ≤ gapCost L i j := by
  unfold gapCost
  rcases (show i.val < j.val ∨ j.val < i.val by omega) with h|h
  · have := Nat.mul_le_mul_right L (show i.val + 1 ≤ j.val from h)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  · have := Nat.mul_le_mul_right L (show j.val + 1 ≤ i.val from h)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega

theorem gap_tri (L : ℕ) (i j k : Fin 5) :
    gapCost L i k ≤ gapCost L i j + gapCost L j k := by unfold gapCost; omega

def fiveDist (x y : Fin 5 × A) :=
  if x.1 = y.1 then P.d x.2 y.2 else
    min (P.d x.2 P.origin + 3 * gapCost L x.1 y.1 + P.d y.2 P.origin)
        (P.d x.2 P.tip + gapCost L x.1 y.1 + P.d y.2 P.tip)

theorem five_comm (x y) : fiveDist P x y = fiveDist P y x := by
  have eq : gapCost L x.1 y.1 = gapCost L y.1 x.1 := Nat.add_comm _ _
  unfold fiveDist
  rw [eq, P.comm x.2 y.2]
  by_cases h : x.1 = y.1
  · rw [if_pos h,if_pos h.symm]
  · rw [if_neg h,if_neg (Ne.symm h)]
    omega

theorem port_span (x) : 4 * L ≤ P.d x P.origin + P.d x P.tip := by
  have h := P.tri P.origin x P.tip
  rwa [P.span,P.comm P.origin x] at h

theorem five_triangle (x y z) :
    fiveDist P x z ≤ fiveDist P x y + fiveDist P y z := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  obtain ⟨k,c⟩ := z
  simp only [fiveDist]
  by_cases h : i = j
  · subst j
    by_cases l : i = k
    · simpa [l] using P.tri a b c
    simp only [l,if_true,if_false]
    have := P.tri a b P.origin
    have := P.tri a b P.tip
    omega
  by_cases l : j = k
  · subst k
    simp only [h,if_true,if_false]
    have := P.tri c b P.origin
    have := P.tri c b P.tip
    have := P.comm b c
    omega
  simp only [h,l,if_false]
  have := port_span P b
  by_cases t : i = k
  · rw [if_pos t]
    have := P.tri a P.origin c
    have := P.tri a P.tip c
    have := P.comm P.origin c
    have := P.comm P.tip c
    have := P.bound a c
    omega
  rw [if_neg t]
  have := gap_tri L i j k
  have := P.bound a P.tip
  have := P.bound c P.tip
  omega

theorem five_bound (x y) : fiveDist P x y ≤ 12 * L := by
  have := P.bound x.2 y.2
  have := P.bound x.2 P.tip
  have := P.bound y.2 P.tip
  have := gap_bound L x.1 y.1
  unfold fiveDist; split <;> omega

def five : Piece (Fin 5 × A) (12 * L) where
  d := fiveDist P
  origin := (0,P.origin)
  tip := (4,P.origin)
  zero := by intro x; simp [fiveDist,P.zero]
  comm := five_comm P
  tri := five_triangle P
  bound := five_bound P
  span := by
    have eq : gapCost L 0 4 = 4 * L := by simp [gapCost]; rfl
    simp only [fiveDist, show (0:Fin 5) ≠ 4 by decide, if_false, eq, P.zero,P.span]
    omega

theorem bridge_costs {i j : Fin 5} (adj : i.val + 1 = j.val) :
    fiveDist P (i,P.origin) (j,P.origin) = 3 * L ∧
    fiveDist P (i,P.tip) (j,P.tip) = L := by
  have ne : i ≠ j := by omega
  have eq : gapCost L i j = L := by
    unfold gapCost; rw [← adj, Nat.add_mul, Nat.one_mul]; omega
  simp only [fiveDist, ne, if_false, eq, P.zero,P.span, P.comm P.tip P.origin]
  constructor <;> omega

theorem no_short_exit {i j : Fin 5} (ne : i ≠ j) (x : A) :
    3 * L ≤ fiveDist P (i,P.origin) (j,x) := by
  have := gap_pos L ne
  simp only [fiveDist,ne,if_false,P.zero,P.span]
  omega

theorem hidden_bridge {i j : Fin 5} (ne : i ≠ j) (x y : A) (hx : L ≤ P.d x P.tip) :
    2 * L ≤ fiveDist P (i,x) (j,y) := by
  have := gap_pos L ne
  simp only [fiveDist,ne,if_false]
  omega

end OrdinalMST.Priority.Arms
