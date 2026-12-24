import OrdinalMST.Priority.Force.Inside
import OrdinalMST.Priority.Force.Port

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}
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

theorem armHits {R : Rel A} {S : Rel B} {T : Rel C}
    (x : Works X.d s a low R) (y : Works Y.d t b low S) (z : Works Z.d p c low T)
    {u v'} (e : lineReq X Y v R S T u v') : Accepted r (i,u) (i,v') := by
  have arm := inArm F h wi
  obtain ⟨hx,hy,hz⟩ := G.children arm x y z
  have pos := G.pos
  rcases e with e|e|e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact F.liftHits h firstInj (G.sealX arm) (fun a b => .inl (by
      change X.d a b < 2*L; have := X.bound a b; omega)) hx e
  · exact F.liftHits h secondInj (G.sealY arm) (fun a b => .inl (by
      change Y.d a b < 2*L; have := Y.bound a b; omega)) hy e
  · exact F.liftHits h lastInj (G.sealZ arm) (fun a b => .inl (by
      change Z.d a b < 2*L; have := Z.bound a b; omega)) hz e
  · exact inXY G F h wi
  · exact inYZ G F h wi

end OrdinalMST.Priority.Arms.Force
end
