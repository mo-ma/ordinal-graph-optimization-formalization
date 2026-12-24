import OrdinalMST.Priority.Force.Shield
import OrdinalMST.Priority.Force.Arm
import OrdinalMST.Priority.Force.Bands

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

/-- The input to a five-arm step, in common distance units. -/
structure Frame (E : Piece A (2*L)) (D : Piece B L) (R : Rel A) (S : Rel B)
    (s : Matrix A) (t : Matrix B) (k : ℕ) where
  z : A
  q : A
  u : B
  pos : 0 < L
  center : ∀ x, E.d x z ≤ L
  same : ∀ x, E.d q x = E.d E.origin x
  diff : q ≠ E.origin
  near : D.d u D.tip = 0
  sx : Tags s k
  sy : Tags t k
  flexE : Flexible E R s (fun _ x => x = z ∨ x = q)
  flexD : Flexible D S t (fun low x => low = true ∧ x = u)

abbrev Arm (A B : Type) := Line B B (A ⊕ B)

namespace Frame
variable {E : Piece A (2*L)} {D : Piece B L} {R : Rel A} {S : Rel B}
  {s : Matrix A} {t : Matrix B} {k : ℕ}
  (F : Frame E D R S s t k)

abbrev W := thirdPiece E D F.z
abbrev P := line (D.scale 2) (D.scale 2) F.W
abbrev Q : Arm A B := last (.inl F.q)
abbrev Ctr : Arm A B := last (.inl F.z)
abbrev extra : Arm A B := first F.u
abbrev htag := hubTag E D F.z F.u s t k
abbrev atag := lineTag (D.scale 2) (D.scale 2) F.W (.inl E.tip) t t F.htag (k+6)
abbrev tag := railTag F.P F.atag (k+6) F.Q
abbrev req := fiveReq F.P (lineReq (D.scale 2) (D.scale 2) (.inl E.tip : A ⊕ B)
    S S (thirdReq E D R S))

def levels (a : Fin 5 → B → ℕ) (b : B → ℕ) (e : Fin 5 → A → ℕ) (d : B → ℕ)
    (i : Fin 5) : Arm A B → ℕ := lineW (a i) b (Sum.elim (e i) d)

variable {a : Fin 5 → B → ℕ} {b d : B → ℕ} {e : Fin 5 → A → ℕ} {J : ℕ}
  (H : ∀ i, Hub E D F.z F.q F.u s t k (e i) d low)
  (G : ∀ i, Good (D.scale 2) (D.scale 2) F.W (.inl E.tip) t t F.htag (k+6)
    (a i) b (Sum.elim (e i) d))
  (M : Bands (levels a b e d) F.Q F.Ctr F.extra low J)
include H G M

theorem rail : Rail F.P F.atag (k+6) F.Q F.Ctr (levels a b e d) low where
  pos := (G 0).pos
  tags := (G 0).tags
  copy := zeroCopy F.P (x := F.Q) (y := F.P.tip)
    (show E.d F.q E.origin = 0 from (F.same _).trans (E.zero _))
  protect := protect (separation E D F.z F.center) ((E.comm _ _).trans E.span)
  prior := (G 0).prior
  before := by
    intro r i h x ne st
    refine ⟨last F.W.origin,by simp [Q,last,W,thirdPiece],F.W.bound (.inl F.q) F.W.origin,?_⟩
    apply (G i).before (z := .inl F.z) (q := .inl F.q) (low := low) ?_ ?_ ?_ h x ne st
    · exact (F.W.comm _ _).trans (third_at_origin E D F.z F.z)
    · exact fun eq => (H i).zt (Sum.inl.inj eq)
    · intro r' run y neq
      exact (H i).beforeQ run neq
  wins := M.wins

theorem works (wa : ∀ i, Works (D.scale 2).d t (a i) low S)
    (wb : Works (D.scale 2).d t b low S)
    (we : ∀ i, Works E.d s (e i) low R) (wd : Works D.d t d low S) :
    Works (five F.P).d F.tag (railW (levels a b e d)) low F.req := by
  have T := F.rail H G M
  rintro r h ⟨i,x⟩ ⟨j,y⟩ (⟨eq,req⟩|⟨adj,hx,hy⟩)
  · change i = j at eq
    subst j
    exact armHits (G i) T h (i := i) rfl (wa i) wb ((H i).works (we i) wd) req
  · change x = F.P.origin at hx
    change y = F.P.origin at hy
    subst x y
    exact T.accept h adj (by simp [Ctr,P,line,last])

end Frame

end OrdinalMST.Priority.Arms.Force
end
