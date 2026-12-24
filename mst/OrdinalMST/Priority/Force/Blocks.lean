import OrdinalMST.Priority.Force.Row

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}
variable {X : Piece A L} {Y : Piece B L} {Z : Piece C L} {v : C}
  {s : Matrix A} {t : Matrix B} {p : Matrix C} {k : ℕ}
  {a : A → ℕ} {b : B → ℕ} {c : C → ℕ} {r : Matrix (Line A B C)}

theorem firstInj : Function.Injective (first : A → Line A B C) := fun _ _ eq => Sum.inl.inj eq
theorem secondInj : Function.Injective (second : B → Line A B C) :=
  fun _ _ eq => Sum.inl.inj (Sum.inr.inj eq)
theorem lastInj : Function.Injective (last : C → Line A B C) :=
  fun _ _ eq => Sum.inr.inj (Sum.inr.inj eq)

variable (G : Good X Y Z v s t p k a b c)
  (h : Run (lineDist X Y Z) (lineTag X Y Z v s t p k) (lineW a b c) low r
    (early X Y Z v s t p k))
include G h

theorem Good.sealX : Sealed r first := by
  rintro x y (z|z|z) ne out
  · exact (out ⟨z,rfl⟩).elim
  · apply h.tie (firstInj.ne ne) (by simp [first])
    · simp only [first,lineDist]
      have := X.bound x y
      omega
    · simp only [first,lineTag,leftTag]
      have := G.sx.small x y
      omega
  · apply h.tie (firstInj.ne ne) (by simp [first])
    · simp only [first,lineDist]
      have := X.bound x y
      omega
    · simp only [first,lineTag,outerTag]
      have := G.sx.small x y
      omega

theorem Good.sealY : Sealed r second := by
  rintro x y (z|z|z) ne out
  · apply h.tie (secondInj.ne ne) (by simp [second])
    · simp only [second,lineDist]
      have := Y.bound x y
      omega
    · simp only [second,lineTag,leftTag]
      have := G.sy.small x y
      omega
  · exact (out ⟨z,rfl⟩).elim
  · apply h.tie (secondInj.ne ne) (by simp [second])
    · simp only [second,lineDist]
      have := Y.bound x y
      omega
    · simp only [second,lineTag,rightTag]
      have := G.sy.small x y
      split_ifs <;> omega

theorem Good.sealZ : Sealed r last := by
  rintro x y (z|z|z) ne out
  · apply h.tie (lastInj.ne ne) (by simp [last])
    · simp only [last,lineDist]
      have := Z.bound x y
      omega
    · simp only [last,lineTag,outerTag]
      have := G.sz.small x y
      omega
  · apply h.tie (lastInj.ne ne) (by simp [last])
    · simp only [last,lineDist]
      have := Z.bound x y
      omega
    · simp only [last,lineTag,rightTag]
      have := G.sz.small x y
      split_ifs <;> omega
  · exact (out ⟨z,rfl⟩).elim

theorem Good.children {R : Rel A} {S : Rel B} {T : Rel C}
    (x : Works X.d s a low R) (y : Works Y.d t b low S) (z : Works Z.d p c low T) :
    (∀ i j, lifted first R i j → Accepted r i j) ∧
    (∀ i j, lifted second S i j → Accepted r i j) ∧
    (∀ i j, lifted last T i j → Accepted r i j) := by
  have pos := G.pos
  refine ⟨?_,?_,?_⟩
  · rintro _ _ ⟨i,j,q,rfl,rfl⟩
    have cl := G.sealX h
    apply cl.lift firstInj
    apply x _ _ _ _ q
    exact cl.sub firstInj h (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun i j => Or.inl (by change X.d i j < _; have := X.bound i j; omega))
  · rintro _ _ ⟨i,j,q,rfl,rfl⟩
    have cl := G.sealY h
    apply cl.lift secondInj
    apply y _ _ _ _ q
    exact cl.sub secondInj h (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun i j => Or.inl (by change Y.d i j < _; have := Y.bound i j; omega))
  · rintro _ _ ⟨i,j,q,rfl,rfl⟩
    have cl := G.sealZ h
    apply cl.lift lastInj
    apply z _ _ _ _ q
    exact cl.sub lastInj h (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun i j => Or.inl (by change Z.d i j < _; have := Z.bound i j; omega))

omit h in
theorem Good.front (sm : c Z.tip < a X.tip) :
    Front (line X Y Z) (line X Y Z).tip (lineTag X Y Z v s t p k) (lineW a b c) where
  far := (line X Y Z).endRadius
  cheap := sm
  last := by
    rintro (x|y|z) ne _
    · have hn : x ≠ X.tip := fun e => ne (congrArg (first : A → Line A B C) e)
      simp [line,lineTag,outerTag,hn]
    · simp only [line,lineTag,outerTag,rightTag,linkTag]
      split_ifs <;> omega
    · simp only [line,lineTag,outerTag]
      have := G.sz.small Z.tip z
      omega

end OrdinalMST.Priority.Arms.Force
end
