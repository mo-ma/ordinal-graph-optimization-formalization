import OrdinalMST.Priority.Force.Across
import OrdinalMST.Priority.Force.Bounds

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}
section
variable {P : Piece A (4*L)} {s : Matrix A} {q c : A} {k : ℕ}
  {w : Fin 5 → A → ℕ} {r : Matrix (Fin 5 × A)} {i j : Fin 5}
variable (G : Rail P s k q c w low)
  (h : Run (fiveDist P) (railTag P s k q) (railW w) low r)
include G h

theorem Rail.sealed {f : B → A} (inj : Function.Injective f)
    (cl : Sealed (pull r (Prod.mk i)) f) (inside : ∀ x y, stage P s k (f x) (f y)) :
    Sealed r ((Prod.mk i) ∘ f) := by
  rintro x y ⟨b,z⟩ ne out
  by_cases eq : i = b
  · subst b
    exact cl x y z ne (by
      rintro ⟨a,rfl⟩
      exact out ⟨a,rfl⟩)
  · exact G.earlierInside h _ (inj.ne ne) (inside x y) eq _

theorem Rail.liftHits {f : B → A} {R : Rel B} (inj : Function.Injective f)
    (cl : Sealed (pull r (Prod.mk i)) f) (inside : ∀ x y, stage P s k (f x) (f y))
    (hits : ∀ u v, lifted f R u v → Accepted (pull r (Prod.mk i)) u v)
    {u v} (e : lifted f R u v) : Accepted r (i,u) (i,v) := by
  have c := G.sealed h inj cl inside
  obtain ⟨x,y,hxy,rfl,rfl⟩ := e
  apply c.lift (fun _ _ eq => inj (congrArg Prod.snd eq)) (x := x) (y := y)
  have acc := hits _ _ ⟨x,y,hxy,rfl,rfl⟩
  intro path
  apply acc
  have aux {z} (p : Before (pull r ((Prod.mk i) ∘ f)) (r (i,f x) (i,f y)) x z) :
      Before (pull r (Prod.mk i)) (r (i,f x) (i,f y)) (f x) (f z) := by
    induction p with
    | refl => exact Before.refl _ _ _
    | tail _ edge ih => exact Relation.ReflTransGen.tail ih edge
  exact aux path

end
section
variable {X : Piece A L} {Y : Piece B L} {Z : Piece C L} {v : C}
  {s : Matrix A} {t : Matrix B} {p : Matrix C} {k : ℕ}
  {a : A → ℕ} {b : B → ℕ} {c : C → ℕ}
variable {q c' : Line A B C} {w : Fin 5 → Line A B C → ℕ}
  {r : Matrix (Fin 5 × Line A B C)} {i : Fin 5}
  (G : Good X Y Z v s t p k a b c)
  (F : Rail (line X Y Z) (lineTag X Y Z v s t p k) k q c' w low)
  (h : Run (fiveDist (line X Y Z)) (railTag (line X Y Z) (lineTag X Y Z v s t p k) k q)
    (railW w) low r)
  (wi : w i = lineW a b c)
include G F h wi

omit G in
theorem inArm :
    Run (lineDist X Y Z) (lineTag X Y Z v s t p k) (lineW a b c) low
      (pull r (Prod.mk i)) (early X Y Z v s t p k) := by
  have := F.arm h i
  rw [wi] at this
  exact this

theorem inXY : Accepted r (i,first X.tip) (i,second Y.tip) := by
  have arm := inArm F h wi
  apply cut (fun e => e.1 = i ∧ ∃ x, e.2 = first x) ⟨rfl,_,rfl⟩ (by simp [first,second])
  rintro ⟨j,u⟩ ⟨b,y⟩ ⟨(eq : j = i),x,ex⟩ hn
  change u = first x at ex
  subst j u
  by_cases ib : i = b
  · subst b
    rcases y with y|y|y
    · exact (hn ⟨rfl,y,rfl⟩).elim
    · exact G.leftBound arm x y
    · exact G.outLeft arm x y
  · exact (G.leftBound arm x Y.tip).trans (F.earlierInside h i
      (show (first x : Line A B C) ≠ second Y.tip by simp [first,second]) (G.xyEarly x Y.tip) ib y).le

theorem inYZ : Accepted r (i,second Y.tip) (i,last v) := by
  have arm := inArm F h wi
  apply cut (fun e => e.1 = i ∧ ¬∃ z, e.2 = last z)
    ⟨rfl,by simp [second,last]⟩ (fun e => e.2 ⟨_,rfl⟩)
  rintro ⟨j,u⟩ ⟨d,y⟩ ⟨(eq : j = i),nx⟩ hn
  subst j
  by_cases id : i = d
  · subst d
    have zz : ∃ z, y = last z := of_not_not fun l => hn ⟨rfl,l⟩
    obtain ⟨z,rfl⟩ := zz
    rcases u with x|b|w
    · exact G.outRight arm x z
    · exact G.rightBound arm b z
    · exact (nx ⟨w,rfl⟩).elim
  · rcases u with x|b|w
    · obtain ⟨j,earlier⟩ := G.witness arm x
      exact (earlier.trans (F.earlierInside h i (show (first x : Line A B C) ≠ second j by simp [first,second])
        (G.xyEarly x j) id y)).le
    · have lt : lineDist X Y Z (second b) (last Z.origin) ≤ 2*L := by
        simp only [second,last,lineDist,Piece.rad,Z.zero]
        have := Y.radius b
        omega
      apply (G.rightBound arm b Z.origin).trans
      apply le_of_lt
      apply h.lt (by simp [second,last]) (by simp [id])
      have ij := gap_pos L id
      have pos := G.pos
      change fiveDist (line X Y Z) (i,second b) (i,last Z.origin) <
        fiveDist (line X Y Z) (i,second b) (d,y)
      simp only [fiveDist,if_true,id,if_false,line,last,second,lineDist]
      simp only [second,last,lineDist] at lt
      have := Z.endRadius
      omega
    · exact (nx ⟨w,rfl⟩).elim
end

end OrdinalMST.Priority.Arms.Force
end
