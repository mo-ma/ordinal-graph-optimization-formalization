import OrdinalMST.Priority.Labels.Canonical

/-! # Forcing a pair before a competing bridge

The forcing test also covers the case where the desired pair itself
is not ready. A guard is a set of possible unfinished predecessors.
It can omit pairs already known to precede the competing bridge.
-/
namespace OrdinalMST.Priority
variable {V : Type*} [PseudoMetricSpace V] {p : V → V → ℕ}
  {σ : Scan V} {a b u v : V}

/-- A ready pair cannot share an endpoint with a later ready pair.
Here we use the comparisons in a strict metric. -/
theorem ready_disjoint (strict : Strict V) (ab : a ≠ b) (uv : u ≠ v)
    (lt : σ.rank a b < σ.rank u v) (r : Ready σ.rank (σ.rank a b) u v) :
    u ≠ a := by
  rintro rfl
  rcases lt_trichotomy (dist u b) (dist u v) with h|h|h
  · exact (lt_irrefl _ (r b ab h))
  · rcases strict ab uv h with h|h
    · rw [h.2] at lt; exact lt_irrefl _ lt
    · exact uv h.1
  · exact lt.not_ge (σ.legal.earlier uv ab h).le

/-- The guard may depend on the scan. To establish closure, only pairs
not yet processed at the time of ab must be accounted for. -/
theorem precedes_of_guard (strict : Strict V) (run : Follows p σ)
    (ab : a ≠ b) (uv : u ≠ v) (C : V → V → Prop)
    (start : C u v) (sym : ∀ {x y}, C x y → C y x) (omitB : ¬ C a b)
    (closed : ∀ {x y z}, C x y → x ≠ y → x ≠ z → dist x z < dist x y →
      σ.rank a b ≤ σ.rank x z → C x z)
    (wins : ∀ {x y}, C x y → x ≠ y → x ≠ a → x ≠ b → y ≠ a → y ≠ b → p x y < p a b) :
    σ.rank u v < σ.rank a b := by
  suffices aux : ∀ k x y, σ.rank x y = k → C x y → x ≠ y → σ.rank x y < σ.rank a b from
    aux _ _ _ rfl start uv
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y eq mem ne
    rcases lt_trichotomy (σ.rank x y) (σ.rank a b) with h|h|h
    · exact h
    · rcases σ.distinct ne ab h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (omitB mem).elim
      · exact (omitB (sym mem)).elim
    have ready {i j} (q : C i j) (nij : i ≠ j) (rk : σ.rank i j = k) :
        Ready σ.rank (σ.rank a b) i j := by
      intro z nz lt
      by_contra! late
      have lt' := (σ.legal.earlier nz nij lt).trans_eq rk
      exact late.not_gt (ih _ lt' _ _ rfl (closed q nij nz lt late) nz)
    have rx := ready mem ne eq
    have ry := ready (sym mem) ne.symm ((σ.legal.symm _ _).trans eq)
    have away {i j} (nij : i ≠ j) (lt : σ.rank a b < σ.rank i j)
        (r : Ready σ.rank (σ.rank a b) i j) : i ≠ a ∧ i ≠ b := by
      refine ⟨ready_disjoint strict ab nij lt r,
        ready_disjoint (σ := σ) strict ab.symm nij ?_ ?_⟩
      · rwa [σ.legal.symm b a]
      · rwa [σ.legal.symm b a]
    have hx := away ne h rx
    have hy := away ne.symm (by rwa [σ.legal.symm y x]) ry
    exact ((wins mem ne hx.1 hx.2 hy.1 hy.2).not_ge (run ab ne h rx ry)).elim

section Labels
variable {n m : ℕ} {q : Fin n → Fin n → ℕ} {e : Fin m → Fin n}

/-- For two pairs in increasing orientation the canonical pattern is
exactly the comparison of their smaller (respectively larger) ends. -/
theorem prefer (hp : Fixed q) (he : Function.Injective e) {Z : Prop} (pat : Pattern q e True True Z)
    {i j a b : Fin m} (ij : i < j) (ab : a < b)
    (ia : i ≠ a) (ib : i ≠ b) (ja : j ≠ a) (jb : j ≠ b)
    (smaller : Z → i < a) (larger : ¬Z → j < b) :
    q (e i) (e j) < q (e a) (e b) := by
  rcases lt_or_gt_of_ne ia with h|h
  · rcases lt_or_gt_of_ne ja with k|k
    · exact (pat i j a b ij k ab).1.mpr trivial
    rcases lt_or_gt_of_ne jb with l|l
    · exact (pat i a j b h k l).2.1.mpr trivial
    · exact (pat i a b j h ab l).2.2.mpr (by by_contra hn; exact l.not_gt (larger hn))
  · have neg : ¬Z := fun hz => h.not_gt (smaller hz)
    have lt := larger neg
    have opp := (pat a i j b h ij lt).2.2
    exact lt_of_le_of_ne (le_of_not_gt (fun x => neg (opp.mp x))) (by
      intro eq
      rcases hp.distinct (he.ne ij.ne) (he.ne ab.ne) eq with w|w
      · exact he.ne ia w.1
      · exact he.ne ib w.1)

end Labels
end OrdinalMST.Priority
