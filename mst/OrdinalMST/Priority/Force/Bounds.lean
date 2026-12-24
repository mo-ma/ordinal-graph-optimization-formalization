import OrdinalMST.Priority.Force.Tip

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}
variable {X : Piece A L} {Y : Piece B L} {Z : Piece C L} {v : C}
  {s : Matrix A} {t : Matrix B} {p : Matrix C} {k : ℕ}
  {a : A → ℕ} {b : B → ℕ} {c : C → ℕ} {r : Matrix (Line A B C)}
variable (G : Good X Y Z v s t p k a b c)
  (h : Run (lineDist X Y Z) (lineTag X Y Z v s t p k) (lineW a b c) low r
    (early X Y Z v s t p k))
include G h

theorem Good.leftBound (x : A) (y : B) :
    r (first X.tip) (second Y.tip) ≤ r (first x) (second y) := by
  by_cases special : x = X.tip ∧ y = Y.tip
  · rw [special.1,special.2]
  refine (G.firstLink h).le.trans (le_trans (b := r (first x) (second Y.origin)) ?_ ?_)
  · by_cases eq : x = X.origin
    · rw [eq]
    rw [h.sym (first X.origin),h.sym (first x)]
    apply le_of_lt
    apply h.tie (by simp [first,second]) (by simp [first,second])
    · simp [first,second,lineDist,Piece.rad,X.zero,Y.zero]
    · simp [first,second,lineTag,leftTag,linkTag,eq,G.fy.ne.symm]
  · by_cases eq : y = Y.origin
    · rw [eq]
    apply le_of_lt
    apply h.tie (by simp [first,second]) (by simp [first,second])
    · simp [first,second,lineDist,Piece.rad,Y.zero]
    · by_cases hx : x = X.origin <;> simp [first,second,lineTag,leftTag,linkTag,eq,G.fy.ne.symm,special,hx,G.fx.ne.symm]

theorem Good.rightBound (y : B) (z : C) :
    r (second Y.tip) (last v) ≤ r (second y) (last z) := by
  by_cases special : y = Y.tip ∧ z = v
  · rw [special.1,special.2]
  refine (G.secondLink h).le.trans (le_trans (b := r (second y) (last Z.origin)) ?_ ?_)
  · by_cases eq : y = Y.origin
    · rw [eq]
    rw [h.sym (second Y.origin),h.sym (second y)]
    apply le_of_lt
    apply h.tie (by simp [second,last]) (by simp [second,last])
    · simp [second,last,lineDist,Piece.rad,Y.zero,Z.zero]
    · simp [second,last,lineTag,rightTag,linkTag,eq,G.fz.ne.symm]
  · by_cases eq : z = Z.origin
    · rw [eq]
    apply le_of_lt
    apply h.tie (by simp [second,last]) (by simp [second,last])
    · simp [second,last,lineDist,Piece.rad,Z.zero]
    · by_cases hy : y = Y.origin <;> simp [second,last,lineTag,rightTag,linkTag,eq,G.fz.ne.symm,special,hy,G.fy.ne.symm]

theorem Good.outLeft (x : A) (z : C) :
    r (first X.tip) (second Y.tip) ≤ r (first x) (last z) := by
  apply (G.leftBound h x Y.origin).trans
  apply le_of_lt
  apply h.lt (by simp [first,second]) (by simp [first,last])
  simp only [first,second,last,lineDist,Piece.rad,Y.zero]
  have := G.pos
  omega

theorem Good.outRight (x : A) (z : C) :
    r (second Y.tip) (last v) ≤ r (first x) (last z) := by
  apply (G.rightBound h Y.origin z).trans
  rw [h.sym (second Y.origin), h.sym (first x)]
  apply le_of_lt
  apply h.lt (by simp [second,last]) (by simp [first,last])
  simp only [first,second,last,lineDist,Piece.rad,Y.zero]
  have := G.pos
  omega

theorem Good.witness (x : A) :
    ∃ y, r (second Y.tip) (last v) < r (first x) (second y) := by
  by_cases eq : x = X.tip
  · subst x
    refine ⟨Y.origin,(G.secondLink h).trans ?_⟩
    rw [h.sym (first X.tip)]
    apply h.lt (by simp [second,last]) (by simp [first,second])
    have := G.pos
    simp only [second,last,first,lineDist,G.fx.far]
    have hy : Y.rad Y.origin = 0 := Y.zero _
    have hz : Z.rad Z.origin = 0 := Z.zero _
    omega
  refine ⟨Y.tip,?_⟩
  rw [h.sym (first x)]
  apply h.tie (by simp [second,last]) (by simp [first,second])
  · simp only [second,last,first,lineDist,G.fy.far,G.fz.far]
    omega
  · simp [second,last,first,lineTag,leftTag,rightTag,linkTag,eq,G.fy.ne]
    split <;> decide

theorem Good.liveXY : Accepted r (first X.tip) (second Y.tip) := by
  apply cut (fun i => ∃ x, i = first x) ⟨_,rfl⟩ (by simp [first,second])
  rintro _ (x|y|z) ⟨i,rfl⟩ hn
  · exact (hn ⟨x,rfl⟩).elim
  · exact G.leftBound h i y
  · exact G.outLeft h i z

theorem Good.liveYZ : Accepted r (second Y.tip) (last v) := by
  apply cut (fun i => ¬ ∃ z, i = last z) (by simp [second,last]) (fun f => f ⟨_,rfl⟩)
  rintro (x|y|z) j hn hj <;> obtain ⟨w,rfl⟩ := of_not_not hj
  · exact G.outRight h x w
  · exact G.rightBound h y w
  · exact (hn ⟨z,rfl⟩).elim

omit h in
theorem Good.works {R : Rel A} {S : Rel B} {T : Rel C}
    (x : Works X.d s a low R) (y : Works Y.d t b low S) (z : Works Z.d p c low T) :
    Works (line X Y Z).d (lineTag X Y Z v s t p k) (lineW a b c) low (lineReq X Y v R S T) := by
  intro r full i j req
  have h : Run (lineDist X Y Z) (lineTag X Y Z v s t p k) (lineW a b c) low r
      (early X Y Z v s t p k) := ⟨full.ord,@full.row,fun _ => full.choose trivial⟩
  obtain ⟨hx,hy,hz⟩ := G.children h x y z
  rcases req with e|e|e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hx _ _ e
  · exact hy _ _ e
  · exact hz _ _ e
  · exact G.liveXY h
  · exact G.liveYZ h

end OrdinalMST.Priority.Arms.Force
end
