import OrdinalMST.Priority.Labels.Local

/-! # Two finite tests for forced acceptances

The first test permits arbitrary interleavings. The second follows a
cut down to its earliest crossing, including crossings outside a block.
-/
namespace OrdinalMST.Priority
variable {m : ℕ} {g : Table (Fin m)} {low : Bool}
  {r : Fin m → Fin m → ℕ} {a b u v : Fin m}

/-- A guard contains the possible unfinished predecessors of uv.
Once ab is ready, every still open pair in the guard must beat ab. -/
theorem Local.before (h : Local g low r) (ab : a ≠ b) (uv : u ≠ v)
    (C : Fin m → Fin m → Prop) (start : C u v)
    (sym : ∀ {x y}, C x y → C y x) (omitB : ¬ C a b)
    (closed : ∀ {x y z}, C x y → x ≠ y → x ≠ z → r x z < r x y →
      r a b ≤ r x z → C x z)
    (wins : ∀ {x y}, C x y → x ≠ y → x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      score low x y < score low a b) : r u v < r a b := by
  suffices aux : ∀ k x y, r x y = k → C x y → x ≠ y → r x y < r a b from
    aux _ _ _ rfl start uv
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y eq mem ne
    rcases lt_trichotomy (r x y) (r a b) with t|t|t
    · exact t
    · rcases h.order.distinct ne ab t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (omitB mem).elim
      · exact (omitB (sym mem)).elim
    have ready {i j} (q : C i j) (nij : i ≠ j) (rk : r i j = k) :
        OpenAt r (r a b) i j := by
      intro z nz lt
      by_contra! late
      exact late.not_gt (ih _ (lt.trans_eq rk) _ _ rfl (closed q nij nz lt late) nz)
    have rx := ready mem ne eq
    have ry := ready (sym mem) ne.symm ((h.order.symm _ _).trans eq)
    have away {i j} (lt : r a b < r i j) (o : OpenAt r (r a b) i j) : i ≠ a ∧ i ≠ b := by
      constructor
      · rintro rfl
        exact lt_irrefl _ (o b ab lt)
      · rintro rfl
        have t' := o a ab.symm (by rw [h.order.symm i a]; exact lt)
        rw [h.order.symm i a] at t'
        exact lt_irrefl _ t'
    have hx := away t rx
    have hy := away (by rwa [h.order.symm y x]) ry
    exact ((wins mem ne hx.1 hx.2 hy.1 hy.2).not_ge
      (h.choose ab ne t hx.1 hx.2 hy.1 hy.2 rx ry)).elim

/-- A set separating u and v suffices if each crossing either follows
uv or has a strictly earlier crossing. In applications an edge leaving
the current block has an earlier internal crossing at its endpoint. -/
theorem accepted_of_cut (P : Fin m → Prop) (hu : P u) (hv : ¬ P v)
    (step : ∀ x y, P x → ¬P y → r u v ≤ r x y ∨
      ∃ a b, P a ∧ ¬P b ∧ r a b < r x y) : Accepted r u v := by
  have bound : ∀ k x y, r x y = k → P x → ¬P y → r u v ≤ r x y := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x y eq hx hy
      rcases step x y hx hy with le|⟨i,j,hi,hj,lt⟩
      · exact le
      · exact (ih _ (lt.trans_eq eq) i j rfl hi hj).trans lt.le
  have stay (z) (path : Before r (r u v) u z) : P z := by
    induction path with
    | refl => exact hu
    | @tail x y _ lt ih =>
      by_contra no
      exact lt.not_ge (bound _ x y rfl ih no)
  exact fun path => hv (stay _ path)

end OrdinalMST.Priority
