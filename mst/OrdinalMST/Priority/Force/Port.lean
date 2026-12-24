import OrdinalMST.Priority.Force.Hub

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}
variable {E : Piece A (2*L)} {D : Piece B L} {z q : A} {u : B}
  {s : Matrix A} {t : Matrix B} {k : ℕ} {a : A → ℕ} {b : B → ℕ}
  {r : Matrix (A ⊕ B)}

def priorPort (E : Piece A (2*L)) (D : Piece B L) : Rel (A ⊕ B)
  | .inl _, .inl _ | .inr _, .inr _ => True
  | .inl x,.inr y | .inr y,.inl x => x = E.origin ∧ y = D.origin

variable (G : Hub E D z q u s t k a b low)
  (h : Run (thirdDist E D z) (hubTag E D z u s t k) (Sum.elim a b) low r)
include G h

theorem Hub.forced : r (.inl E.origin) (.inr D.origin) < r (.inl z) (.inr u) := by
  refine h.guard (by simp) (by simp) (priorPort E D) ⟨rfl,rfl⟩ ?_ ?_ ?_ ?_
  · rintro (x|x) (y|y) h <;> exact h
  · exact fun e => G.zo e.1
  · rintro (x|x) (y|y) (j|j) mem ne nz lt late <;> try exact True.intro
    · exact (lt.not_ge (G.sealE h x y (.inr j) (fun e => ne (congrArg Sum.inl e)) (by simp)).le).elim
    · obtain ⟨ex,ey⟩ := (show x = E.origin ∧ y = D.origin from mem)
      subst x y
      by_cases eq : j = D.origin
      · exact ⟨rfl,eq⟩
      exfalso
      apply lt.not_ge
      apply le_of_lt
      apply h.tie (by simp) (by simp)
      · rw [(seed_ports E D z G.center _).1,(seed_ports E D z G.center _).1]
      · simp [hubTag,portTag,eq,G.zo.symm]
    · obtain ⟨ey,ex⟩ := (show y = E.origin ∧ x = D.origin from mem)
      subst x y
      by_cases eq : j = E.origin
      · exact ⟨eq,rfl⟩
      exfalso
      apply lt.not_ge
      apply le_of_lt
      apply h.tie (by simp) (by simp)
      · rw [third_at_origin,third_at_origin]
      · simp [hubTag,portTag,eq]
        split_ifs <;> omega
    · exact (lt.not_ge (G.sealD h x y (.inl j) (fun e => ne (congrArg Sum.inr e)) (by simp)).le).elim
  · exact fun {_ _} _ ne xa xb ya yb _ => G.win _ _ ne xa xb ya yb

theorem Hub.allCross (x : A) (y : B) :
    r (.inl E.origin) (.inr D.origin) ≤ r (.inl x) (.inr y) := by
  by_cases special : x = E.origin ∧ y = D.origin
  · rw [special.1,special.2]
  refine (G.forced h).le.trans (le_trans (b := r (.inl z) (.inr y)) ?_ ?_)
  · by_cases eq : y = u
    · rw [eq]
    apply le_of_lt
    apply h.tie (by simp) (by simp)
    · simp [thirdDist,G.near]
    · simp [hubTag,portTag,G.zo,eq]
      split <;> omega
  · by_cases eq : x = z
    · rw [eq]
    rw [h.sym (.inl z),h.sym (.inl x)]
    apply le_of_lt
    apply h.tie (by simp) (by simp)
    · simp only [thirdDist,E.zero]
      omega
    · simp [hubTag,portTag,eq,G.zo,special]
      split_ifs <;> omega

omit h in
theorem Hub.works {R : Rel A} {S : Rel B}
    (e : Works E.d s a low R) (d : Works D.d t b low S) :
    Works (thirdPiece E D z).d (hubTag E D z u s t k) (Sum.elim a b) low (thirdReq E D R S) := by
  intro r h x y req
  rcases req with ⟨i,j,hit,rfl,rfl⟩|⟨i,j,hit,rfl,rfl⟩|⟨rfl,rfl⟩
  · have cl := G.sealE h
    have inj : Function.Injective (Sum.inl : A → A ⊕ B) := fun _ _ e => Sum.inl.inj e
    exact cl.lift inj (e _ (cl.sub inj h (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) (fun _ _ => trivial)) _ _ hit)
  · have cl := G.sealD h
    have inj : Function.Injective (Sum.inr : B → A ⊕ B) := fun _ _ e => Sum.inr.inj e
    exact cl.lift inj (d _ (cl.sub inj h (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ => rfl) (fun _ _ => trivial)) _ _ hit)
  · apply cut (fun i => ∃ x, i = Sum.inl x) ⟨_,rfl⟩ (by simp)
    rintro _ (a|b) ⟨i,rfl⟩ hn
    · exact (hn ⟨a,rfl⟩).elim
    · exact G.allCross h _ _

end OrdinalMST.Priority.Arms.Force
end
