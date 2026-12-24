import OrdinalMST.Priority.Force.Row

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

/- Only strict level inequalities between disjoint pairs matter.
With smaller-endpoint priority the unique inherited spare may move
arbitrarily. With larger-endpoint priority interleave bridge and
center copies in increasing arm order. -/
def bridge (low : Bool) (J : ℕ) (i : Fin 5) :=
  if low then J + 1 + i.val else J + 2*i.val

def mid (low : Bool) (J : ℕ) (i : Fin 5) :=
  if low then J else J + 2*i.val + 1

structure Bands (w : Fin 5 → A → ℕ) (q c extra : A) (low : Bool) (J : ℕ) : Prop where
  top : ∀ i, w i q = bridge low J i
  center : ∀ i, w i c = mid low J i
  rest : ∀ i x, x ≠ q → x ≠ c → w i x < J ∨
    (low = true ∧ (w i x = J ∨ (i = 4 ∧ x = extra)))

variable {w : Fin 5 → A → ℕ} {q c extra : A} {J : ℕ}
variable (G : Bands w q c extra low J)
include G

theorem Bands.wins (i j : Fin 5) (adj : i.val + 1 = j.val)
    (x y : Fin 5 × A) (xi : x.1.val ≤ j.val) (yi : y.1.val ≤ j.val) (ne : x ≠ y)
    (xa : x ≠ (i,q)) (xb : x ≠ (j,q)) (ya : y ≠ (i,q)) (yb : y ≠ (j,q))
    (xc : x ≠ (j,c)) (yc : y ≠ (j,c)) :
    price low (w x.1 x.2) (w y.1 y.2) < price low (w i q) (w j q) := by
  let bound := price low (w i q) (w j q)
  have small (p : Fin 5 × A) (pi : p.1.val ≤ j.val)
      (pa : p ≠ (i,q)) (pb : p ≠ (j,q)) (pc : p ≠ (j,c)) :
      w p.1 p.2 < bound ∨ low = true ∧ p = (4,extra) := by
    rcases p with ⟨l,u⟩
    change l.val ≤ j.val at pi
    change w l u < bound ∨ _
    by_cases uq : u = q
    · subst u
      have n1 : l ≠ i := fun e => pa (by rw [e])
      have n2 : l ≠ j := fun e => pb (by rw [e])
      left; unfold bound; rw [G.top,G.top,G.top]
      cases low <;> simp only [price,bridge,if_true,Bool.false_eq_true,if_false] <;> omega
    by_cases uc : u = c
    · subst u
      have n : l ≠ j := fun e => pc (by rw [e])
      left; unfold bound; rw [G.center,G.top,G.top]
      cases low <;> simp only [price,bridge,mid,if_true,Bool.false_eq_true,if_false] <;> omega
    rcases G.rest l u uq uc with lt|⟨hl,eq|⟨rfl,rfl⟩⟩
    · left; unfold bound; rw [G.top,G.top]
      cases low <;> simp only [price,bridge,if_true,Bool.false_eq_true,if_false] <;> omega
    · left; unfold bound; rw [G.top,G.top,hl,eq]; simp [bridge,price]; omega
    · exact .inr ⟨hl,rfl⟩
  have X := small x xi xa xb xc
  have Y := small y yi ya yb yc
  change price low _ _ < bound
  cases low
  · exact max_lt (X.resolve_right (by simp)) (Y.resolve_right (by simp))
  · rcases X with a|⟨_,a⟩
    · exact (min_le_left _ _).trans_lt a
    · exact (min_le_right _ _).trans_lt (Y.resolve_right (fun b => ne (a.trans b.2.symm)))

omit G in
theorem innerWin {u : A → ℕ} {i : Fin 5} {z v : A}
    (hz : u z = mid low J i) (hq : u q = bridge low J i)
    (hv : low = true → u v = J)
    (rest : ∀ x, x ≠ z → x ≠ q → x ≠ v → u x < J)
    (x y) (ne : x ≠ y) (xz : x ≠ z) (xv : x ≠ v) (yz : y ≠ z) (yv : y ≠ v) :
    price low (u x) (u y) < price low (u z) (u v) := by
  cases low
  · have small (a) (az : a ≠ z) (av : a ≠ v) : u a < u z := by
      rw [hz]; by_cases aq : a = q
      · rw [aq,hq]; simp [bridge,mid]
      have := rest _ az aq av
      simp [mid]; omega
    exact (max_lt (small x xz xv) (small y yz yv)).trans_le (le_max_left _ _)
  · rw [hz,hv rfl]
    change min _ _ < min J J
    rw [min_self]
    by_cases eq : x = q
    · exact (min_le_right _ _).trans_lt (rest _ yz (fun e => ne (eq.trans e.symm)) yv)
    · exact (min_le_left _ _).trans_lt (rest _ xz eq xv)

end OrdinalMST.Priority.Arms.Force
end
