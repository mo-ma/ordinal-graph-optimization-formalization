import OrdinalMST.Priority.Force.Grade

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

namespace Frame
variable {E : Piece A (2*L)} {D : Piece B L} {R : Rel A} {S : Rel B}
  {s : Matrix A} {t : Matrix B} {k : ℕ}
  (F : Frame E D R S s t k)

theorem distinct : F.q ≠ F.z := by
  intro eq
  have h := F.center E.tip
  rw [← eq,E.comm,F.same,E.span] at h
  have := F.pos
  omega

variable [Fintype A] [Fintype B]

/-- Choose a common cut-off above all the ordinary levels, then set
the special copies at and above this cut-off. The spare in the last
arm remains available to the parent. -/
theorem assign (low : Bool) (u o : ℕ) (lt : u < o) :
    ∃ w : Fin 5 × Arm A B → ℕ, ∀ a, (∀ x, ¬(low = true ∧ x = (4,F.extra)) → a x = w x) →
      Play (five F.P) F.req F.tag low u o a ∧ Tags F.tag (2*(k+6)+40) := by
  choose x hx using (fun i : Fin 5 => F.flexD low (if i = 0 then o else u) (o+1)
    (by split <;> omega))
  obtain ⟨b,hb⟩ := F.flexD low u (o+1) (by omega)
  obtain ⟨f,hf⟩ := F.flexE low u (o+1) (by omega)
  obtain ⟨j1,h1⟩ := ceiling (fun p : Fin 5 × B => x p.1 p.2)
  obtain ⟨j2,h2⟩ := ceiling b
  obtain ⟨j3,h3⟩ := ceiling f
  let J := j1+j2+j3
  have cx (i l) : x i l < J := (h1 (i,l)).trans_le (by unfold J; omega)
  have cb (l) : b l < J := (h2 l).trans_le (by unfold J; omega)
  have cf (l) : f l < J := (h3 l).trans_le (by unfold J; omega)
  let e (i : Fin 5) (l : A) :=
    if l = F.z then mid low J i else if l = F.q then bridge low J i else f l
  let d (l : B) := if low = true ∧ l = F.u then J else b l
  refine ⟨railW (levels x b e d),?_⟩
  intro w hw
  let a (i : Fin 5) (l : B) := w (i,first l)
  have reg (i l) (h : ¬(low = true ∧ i = (4 : Fin 5) ∧ l = F.u)) : a i l = x i l := by
    apply hw (i,first l)
    rintro ⟨hl,eq⟩
    exact h ⟨hl,congrArg Prod.fst eq,firstInj (congrArg Prod.snd eq)⟩
  have eq : w = railW (levels a b e d) := by
    funext p
    rcases p with ⟨i,l|l|l⟩
    · rfl
    · exact hw _ (by simp [extra,first])
    · exact hw _ (by simp [extra,first])
  rw [eq]
  have g : Grade F low u o J a b e d := by
    refine ⟨lt,?_,hb b (fun _ _ => rfl),?_,?_,?_,cb,?_,?_,?_,?_,?_⟩
    · intro i
      apply hx i
      intro l n
      exact reg i l (fun p => n ⟨p.1,p.2.2⟩)
    · intro i
      apply hf
      intro l n
      simp only [e,if_neg (fun h => n (.inl h)),if_neg (fun h => n (.inr h))]
    · exact hb d (fun l n => if_neg n)
    · intro i l
      by_cases h : low = true ∧ i = (4 : Fin 5) ∧ l = F.u
      · exact .inr h
      · exact .inl ((reg i l h).trans_lt (cx i l))
    · intro i; simp [e]
    · intro i; simp [e,F.distinct]
    · intro i l nz nq; simp [e,nz,nq,cf]
    · intro hl; simp [d,hl]
    · intro l; unfold d; split
      · exact .inr (by assumption)
      · exact .inl (cb _)
  exact g.result

theorem flex : Flexible (five F.P) F.req F.tag (fun l x => l = true ∧ x = (4,F.extra)) := by
  intro low u o lt
  obtain ⟨w,h⟩ := F.assign low u o lt
  exact ⟨w,fun a ha => (h a ha).1⟩

theorem tags : Tags F.tag (2*(k+6)+40) := by
  obtain ⟨w,h⟩ := F.assign true 0 1 (by decide)
  exact (h w (fun _ _ => rfl)).2

end Frame

end OrdinalMST.Priority.Arms.Force
end
