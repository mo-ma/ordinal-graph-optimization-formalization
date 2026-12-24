import OrdinalMST.Priority.Force.Inside
import OrdinalMST.Priority.Force.Port

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}
variable {X : Piece A L} {Y : Piece B L} {Z : Piece C L} {v : C}
  {s : Matrix A} {t : Matrix B} {p : Matrix C} {k : ℕ}
  {a : A → ℕ} {b : B → ℕ} {c : C → ℕ}

variable (G : Good X Y Z v s t p k a b c)
include G

theorem Good.prior (x) (out : ¬early X Y Z v s t p k (first X.tip) x) :
    3*L ≤ lineDist X Y Z (first X.tip) x := by
  rcases x with x|y|z
  · exact (out (.inl (by change X.d X.tip x < 2*L; have := X.bound X.tip x; have := G.pos; omega))).elim
  · exact (out (G.xyEarly _ _)).elim
  · simp only [first,lineDist,X.endRadius]; omega

omit G in
theorem noOuter {x : A} {z : C} (h : early X Y Z v s t p k (last z) (first x)) : False := by
  simp only [early,first,last,lineDist,lineTag,outerTag] at h
  omega

omit G in
theorem atRight {y : B} {z : C} (far : Z.rad z = L)
    (h : early X Y Z v s t p k (last z) (second y)) : z = v := by
  by_contra ne
  simp only [early,last,second,lineDist,lineTag,rightTag,ne,and_false,if_false,far] at h
  omega

omit G in
theorem protect (sep : ∀ z, Z.rad z < L → Z.d z Z.tip = L) (endpt : Z.d v Z.tip = L)
    (x y) (h : early X Y Z v s t p k x y) :
    L ≤ lineDist X Y Z x (last Z.tip) ∨ lineDist X Y Z x y ≤ L := by
  rcases x with x|x|x
  · left; simp only [last,lineDist]; omega
  · left; simp only [last,lineDist]; omega
  · rcases y with y|y|y
    · exact (noOuter h).elim
    · left
      change L ≤ Z.d x Z.tip
      rcases (show Z.rad x ≤ L from Z.radius x).eq_or_lt with eq|lt
      · rw [atRight eq h,endpt]
      · exact (sep x lt).ge
    · exact .inr (Z.bound _ _)

theorem Good.before {z q : C} (far : Z.rad z = L) (ne : z ≠ v)
    (before : ∀ r, Run Z.d p c low r → ∀ x, z ≠ x → r z x < r q Z.origin)
    {r} (h : Run (lineDist X Y Z) (lineTag X Y Z v s t p k) (lineW a b c) low r
      (early X Y Z v s t p k)) (x) (diff : last z ≠ x)
    (st : early X Y Z v s t p k (last z) x) :
    r (last z) x < r (last q) (last Z.origin) := by
  rcases x with x|y|w
  · exact (noOuter st).elim
  · exact (ne (atRight far st)).elim
  · apply before (pull r last) _ w (fun e => diff (congrArg last e))
    exact (G.sealZ h).sub lastInj h (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      (fun i j => .inl (by change Z.d i j < 2*L; have := Z.bound i j; have := G.pos; omega))

omit G in
theorem zeroCopy (P : Piece A L) {x y} (eq : P.d x y = 0) (u) : P.d u x = P.d u y := by
  have h := P.tri u x y
  have i := P.tri u y x
  rw [P.comm y x] at i
  omega

end OrdinalMST.Priority.Arms.Force
end
