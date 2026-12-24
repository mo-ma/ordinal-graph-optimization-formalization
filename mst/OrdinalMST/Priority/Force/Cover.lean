import OrdinalMST.Priority.Force.Run

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

/-- Map the labelled construction to the original sites. Each required
connection of sites has at least one prescribed representative. -/
structure Cover (X : Piece A L) (R : Rel A) (Y : Piece B L) (S : Rel B) where
  f : A → B
  onto : Function.Surjective f
  origin : f X.origin = Y.origin
  tip : f X.tip = Y.tip
  dist : ∀ x y, X.d x y = Y.d (f x) (f y)
  need : ∀ x y, S x y → ∃ i j, f i = x ∧ f j = y ∧ R i j

variable {A' B' C' : Type} {X : Piece A L} {Y : Piece B L} {Z : Piece C L}
  {X' : Piece A' L} {Y' : Piece B' L} {Z' : Piece C' L}
  {R : Rel A} {S : Rel B} {T : Rel C} {R' : Rel A'} {S' : Rel B'} {T' : Rel C'}

def mapLine (f : A → A') (g : B → B') (h : C → C') : Line A B C → Line A' B' C'
  | .inl x => first (f x)
  | .inr (.inl x) => second (g x)
  | .inr (.inr x) => last (h x)

def lineCover (x : Cover X R X' R') (y : Cover Y S Y' S') (z : Cover Z T Z' T')
    {v : C} {v' : C'} (hv : z.f v = v') :
    Cover (line X Y Z) (lineReq X Y v R S T) (line X' Y' Z') (lineReq X' Y' v' R' S' T') where
  f := mapLine x.f y.f z.f
  origin := congrArg first x.tip
  tip := congrArg last z.tip
  onto := by
    rintro (a|b|c)
    · obtain ⟨i,rfl⟩ := x.onto a; exact ⟨first i,rfl⟩
    · obtain ⟨i,rfl⟩ := y.onto b; exact ⟨second i,rfl⟩
    · obtain ⟨i,rfl⟩ := z.onto c; exact ⟨last i,rfl⟩
  dist := by
    rintro (a|a|a) (b|b|b) <;> simp only [line,mapLine,first,second,last,lineDist,Piece.rad,
      x.dist,y.dist,z.dist,x.origin,y.origin,z.origin]
  need := by
    rintro _ _ (⟨a,b,q,rfl,rfl⟩|⟨a,b,q,rfl,rfl⟩|⟨a,b,q,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · obtain ⟨i,j,rfl,rfl,h⟩ := x.need _ _ q
      exact ⟨first i,first j,rfl,rfl,.inl ⟨i,j,h,rfl,rfl⟩⟩
    · obtain ⟨i,j,rfl,rfl,h⟩ := y.need _ _ q
      exact ⟨second i,second j,rfl,rfl,.inr (.inl ⟨i,j,h,rfl,rfl⟩)⟩
    · obtain ⟨i,j,rfl,rfl,h⟩ := z.need _ _ q
      exact ⟨last i,last j,rfl,rfl,.inr (.inr (.inl ⟨i,j,h,rfl,rfl⟩))⟩
    · exact ⟨first X.tip,second Y.tip,congrArg first x.tip,congrArg second y.tip,
        .inr (.inr (.inr (.inl ⟨rfl,rfl⟩)))⟩
    · exact ⟨second Y.tip,last v,congrArg second y.tip,congrArg last hv,
        .inr (.inr (.inr (.inr ⟨rfl,rfl⟩)))⟩

def thirdCover {E : Piece A (2*L)} {E' : Piece A' (2*L)}
    (x : Cover E R E' R') (y : Cover Y S Y' S') {z : A} {z' : A'} (hz : x.f z = z') :
    Cover (thirdPiece E Y z) (thirdReq E Y R S)
      (thirdPiece E' Y' z') (thirdReq E' Y' R' S') where
  f := Sum.map x.f y.f
  origin := congrArg Sum.inr y.origin
  tip := congrArg Sum.inl x.origin
  onto := by
    rintro (a|b)
    · obtain ⟨i,rfl⟩ := x.onto a; exact ⟨.inl i,rfl⟩
    · obtain ⟨i,rfl⟩ := y.onto b; exact ⟨.inr i,rfl⟩
  dist := by
    rintro (a|a) (b|b) <;> simp [thirdPiece,thirdDist,x.dist,y.dist,hz,y.tip]
  need := by
    rintro _ _ (⟨a,b,q,rfl,rfl⟩|⟨a,b,q,rfl,rfl⟩|⟨rfl,rfl⟩)
    · obtain ⟨i,j,rfl,rfl,h⟩ := x.need _ _ q
      exact ⟨.inl i,.inl j,rfl,rfl,.inl ⟨i,j,h,rfl,rfl⟩⟩
    · obtain ⟨i,j,rfl,rfl,h⟩ := y.need _ _ q
      exact ⟨.inr i,.inr j,rfl,rfl,.inr (.inl ⟨i,j,h,rfl,rfl⟩)⟩
    · exact ⟨.inl E.origin,.inr Y.origin,congrArg Sum.inl x.origin,congrArg Sum.inr y.origin,
        .inr (.inr ⟨rfl,rfl⟩)⟩

def fiveCover {P : Piece A (4*L)} {P' : Piece A' (4*L)} (x : Cover P R P' R') :
    Cover (five P) (fiveReq P R) (five P') (fiveReq P' R') where
  f i := (i.1,x.f i.2)
  origin := Prod.ext rfl x.origin
  tip := Prod.ext rfl x.origin
  onto := by
    rintro ⟨i,a⟩
    obtain ⟨a,rfl⟩ := x.onto a
    exact ⟨(i,a),rfl⟩
  dist := by
    rintro ⟨i,a⟩ ⟨j,b⟩
    simp [five,fiveDist,x.dist,x.tip,x.origin]
  need := by
    rintro ⟨i,a⟩ ⟨j,b⟩ (⟨eq,h⟩|⟨adj,ha,hb⟩)
    · obtain ⟨k,l,rfl,rfl,e⟩ := x.need a b h
      exact ⟨(i,k),(j,l),rfl,rfl,.inl ⟨eq,e⟩⟩
    · exact ⟨(i,P.origin),(j,P.origin),Prod.ext rfl (x.origin.trans ha.symm),
        Prod.ext rfl (x.origin.trans hb.symm),.inr ⟨adj,rfl,rfl⟩⟩

def Cover.scale (x : Cover X R X' R') (k : ℕ) :
    Cover (X.scale k) R (X'.scale k) R' :=
  ⟨x.f,x.onto,x.origin,x.tip,fun i j => congrArg (k * ·) (x.dist i j),x.need⟩

end OrdinalMST.Priority.Arms.Force
end
