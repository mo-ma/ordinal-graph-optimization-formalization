import OrdinalMST.Priority.Arms.Reduction

/-! # A complete check of the first nontrivial seed

Use labels 0,1,2 for the tips and 3,4,5 for the origins. The two
designated links share the middle tip. The first cheap link precedes
the second cheap link in the row of the middle origin. This gives
the middle tip time to finish its first expensive link.
-/
noncomputable section
namespace OrdinalMST.Priority.Arms
namespace FirstSeed

private abbrev I := Fin 6

private def site (i : I) : Line Bool Bool Bool :=
  if i = 0 then first true else if i = 1 then second true else if i = 2 then last true
  else if i = 3 then first false else if i = 4 then second false else last false

private def tag (x y : I) : ℕ :=
  if x.val+3 = y.val ∨ y.val+3 = x.val then 0 else x.val+y.val+1

private def t := copied (design 0 0) site tag

private abbrev prior (x y z : I) :=
  x ≠ y ∧ x ≠ z ∧ (t.d x y < t.d x z ∨ t.d x y = t.d x z ∧ t.tag x y < t.tag x z)

private theorem earlier {r : I → I → ℕ} {low} (h : Local t low r) {x y z}
    (q : prior x y z) : r x y < r x z := h.row q.1 q.2.1 q.2.2

private theorem comparisons {r : I → I → ℕ} {low} (h : Local t low r) :
    r 0 1 < r 3 4 ∧ r 1 2 < r 4 5 := by
  have a : r 0 3 < r 3 4 := by
    rw [h.order.symm 0 3]; exact h.row (by decide) (by decide) (by decide)
  have b : r 1 4 < r 3 4 := by
    rw [h.order.symm 1 4,h.order.symm 3 4]; exact h.row (by decide) (by decide) (by decide)
  have c : r 3 4 < r 4 5 := by
    rw [h.order.symm 3 4]; exact h.row (by decide) (by decide) (by decide)
  have d : r 2 5 < r 4 5 := by
    rw [h.order.symm 2 5,h.order.symm 4 5]; exact h.row (by decide) (by decide) (by decide)
  have e : r 0 1 < r 3 4 := by
    by_contra! late
    have ne : r 3 4 ≠ r 0 1 := by
      intro eq
      have q := h.order.distinct (i := 3) (j := 4) (x := 0) (y := 1) (by decide) (by decide) eq
      revert q; decide
    have win : score low (0:I) 1 < score low 3 4 := by cases low <;> decide
    apply win.not_ge
    apply h.choose (by decide) (by decide) (lt_of_le_of_ne late ne)
      (by decide) (by decide) (by decide) (by decide)
    · intro z nz lt
      have test : ∀ z, 0 ≠ z → z ≠ 1 → z ≠ 3 → prior 0 1 z := by decide
      by_cases x : z = 1
      · subst z; exact (lt_irrefl _ lt).elim
      by_cases y : z = 3
      · subst z; exact a
      exact (lt.not_ge (earlier h (test z nz x y)).le).elim
    · intro z nz lt
      have test : ∀ z, 1 ≠ z → z ≠ 0 → z ≠ 4 → prior 1 0 z := by decide
      by_cases x : z = 0
      · subst z; exact (lt_irrefl _ lt).elim
      by_cases y : z = 4
      · subst z; exact b
      exact (lt.not_ge (earlier h (test z nz x y)).le).elim
  refine ⟨e,?_⟩
  by_contra! late
  have ne : r 4 5 ≠ r 1 2 := by
    intro eq
    have q := h.order.distinct (i := 4) (j := 5) (x := 1) (y := 2) (by decide) (by decide) eq
    revert q; decide
  have win : score low (1:I) 2 < score low 4 5 := by cases low <;> decide
  apply win.not_ge
  apply h.choose (by decide) (by decide) (lt_of_le_of_ne late ne)
    (by decide) (by decide) (by decide) (by decide)
  · intro z nz lt
    have test : ∀ z, 1 ≠ z → z ≠ 0 → z ≠ 2 → z ≠ 4 → prior 1 2 z := by decide
    by_cases x : z = 0
    · subst z; rw [h.order.symm 1 0]; exact e.trans c
    by_cases y : z = 2
    · subst z; exact (lt_irrefl _ lt).elim
    by_cases w : z = 4
    · subst z; exact b.trans c
    exact (lt.not_ge (earlier h (test z nz x y w)).le).elim
  · intro z nz lt
    have test : ∀ z, 2 ≠ z → z ≠ 1 → z ≠ 5 → prior 2 1 z := by decide
    by_cases x : z = 1
    · subst z; exact (lt_irrefl _ lt).elim
    by_cases y : z = 5
    · subst z; exact d
    exact (lt.not_ge (earlier h (test z nz x y)).le).elim

private abbrev cutTest (P : I → Prop) (u v a b : I) :=
  ∀ x y, P x → ¬P y →
    x = u ∧ y = v ∨ x = a ∧ y = b ∨ (∃ z, P z ∧ prior y z x) ∨ ∃ z, ¬P z ∧ prior x z y

private theorem by_cut {r : I → I → ℕ} {low} (h : Local t low r)
    {u v a b : I} (P : I → Prop) (hu : P u) (hv : ¬P v)
    (le : r u v ≤ r a b) (ok : cutTest P u v a b) : Accepted r u v := by
  apply accepted_of_cut P hu hv
  intro x y hx hy
  rcases ok x y hx hy with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨z,hz,q⟩|⟨z,hz,q⟩
  · exact .inl le_rfl
  · exact .inl le
  · right
    refine ⟨z,y,hz,hy,?_⟩
    rw [h.order.symm z y,h.order.symm x y]
    exact earlier h q
  · exact .inr ⟨x,z,hx,hz,earlier h q⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem arrangement (low : Bool) : Arrangement (design 0 0) 6 low := by
  refine ⟨site,tag,?_,?_,?_⟩
  · rintro ((_|_)|(_|_)|(_|_))
    · exact ⟨3,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨5,rfl⟩
    · exact ⟨2,rfl⟩
  · decide
  intro r h x y need
  obtain ⟨e,f⟩ := comparisons h
  change lineReq unitPair unitPair true (pair false true) (pair false true)
    (pair false true) x y at need
  rcases need with ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩|⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩|
    ⟨_,_,⟨rfl,rfl⟩,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨3,0,rfl,rfl,by_cut h (fun i => i = 3) (by decide) (by decide)
      (le_refl _) (by decide)⟩
  · exact ⟨4,1,rfl,rfl,by_cut h (fun i => i = 4) (by decide) (by decide)
      (le_refl _) (by decide)⟩
  · exact ⟨5,2,rfl,rfl,by_cut h (fun i => i = 5) (by decide) (by decide)
      (le_refl _) (by decide)⟩
  · exact ⟨0,1,rfl,rfl,by_cut h (fun i => i = 0 ∨ i = 3) (by decide) (by decide)
      e.le (by decide)⟩
  · exact ⟨1,2,rfl,rfl,by_cut h (fun i => i ≠ 2 ∧ i ≠ 5) (by decide) (by decide)
      f.le (by decide)⟩
end FirstSeed
end OrdinalMST.Priority.Arms
end
