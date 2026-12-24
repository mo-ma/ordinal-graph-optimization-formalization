import OrdinalMST.Priority.Arms.Layout
import OrdinalMST.Priority.Arms.Third

/-! # Required connections within one arm -/
noncomputable section
namespace OrdinalMST.Priority.Arms
variable {A B C : Type} {L : ℕ} {R : A → A → Prop} {S : B → B → Prop} {T : C → C → Prop}
  {M N K G H J : ℝ}

def lifted (f : A → B) (R : A → A → Prop) (x y : B) : Prop :=
  ∃ a b, R a b ∧ x = f a ∧ y = f b

def pair (u v x y : A) := x = u ∧ y = v

def first (x : A) : Line A B C := .inl x
def second (y : B) : Line A B C := .inr (.inl y)
def last (z : C) : Line A B C := .inr (.inr z)

def lineReq (X : Piece A L) (Y : Piece B L) (v : C)
    (R : A → A → Prop) (S : B → B → Prop) (T : C → C → Prop) (x y : Line A B C) :=
  lifted first R x y ∨ lifted second S x y ∨ lifted last T x y ∨
    pair (first X.tip) (second Y.tip) x y ∨ pair (second Y.tip) (last v) x y

theorem line_layout (X : Piece A L) (Y : Piece B L) (Z : Piece C L) (v : C)
    (hv : Z.rad v = L)
    (a : Layout X.d R Set.univ M G) (b : Layout Y.d S Set.univ N H)
    (c : Layout Z.d T Set.univ K J) :
    Layout (line X Y Z).d (lineReq X Y v R S T) Set.univ
      (M + N + K + 2*L) (G + H + J + 4*L) := by
  let Q := lineReq X Y v R S T
  let l : A → Line A B C := first
  let m : B → Line A B C := second
  let r : C → Line A B C := last
  let D := (line X Y Z).d
  have left := a.embed (D := D) (Q := Q) l (fun _ _ h => Sum.inl.inj h)
    (fun _ _ => rfl) (fun x y h => .inl ⟨x,y,h,rfl,rfl⟩)
  have mid := b.embed (D := D) (Q := Q) m (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
    (fun _ _ => rfl) (fun x y h => .inr (.inl ⟨x,y,h,rfl,rfl⟩))
  have right := c.embed (D := D) (Q := Q) r (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))
    (fun _ _ => rfl) (fun x y h => .inr (.inr (.inl ⟨x,y,h,rfl,rfl⟩)))
  have dis : Disjoint (l '' Set.univ) (m '' Set.univ) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩; cases e
  have dis' : Disjoint (l '' Set.univ ∪ m '' Set.univ) (r '' Set.univ) := by
    apply Set.disjoint_left.mpr
    rintro _ (⟨x,_,rfl⟩|⟨y,_,rfl⟩) ⟨z,_,e⟩ <;> cases e
  have full : (l '' Set.univ ∪ m '' Set.univ) ∪ r '' Set.univ = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (x|y|z)
    · exact .inl (.inl ⟨x,trivial,rfl⟩)
    · exact .inl (.inr ⟨y,trivial,rfl⟩)
    · exact .inr ⟨z,trivial,rfl⟩
  have lm := left.link mid dis ⟨X.origin,trivial,rfl⟩ ⟨Y.origin,trivial,rfl⟩
    ⟨X.tip,trivial,rfl⟩ ⟨Y.tip,trivial,rfl⟩ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))
  have all := lm.link right dis' (Or.inr ⟨Y.origin,trivial,rfl⟩) ⟨Z.origin,trivial,rfl⟩
    (Or.inr ⟨Y.tip,trivial,rfl⟩) ⟨v,trivial,rfl⟩ (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))
  have low : D (m Y.origin) (r Z.origin) = L := by
    simp [D,line,lineDist,m,r,second,last,Piece.rad,Y.zero,Z.zero]
  have high : D (m Y.tip) (r v) = 2*L := by
    change L + max (Y.rad Y.tip) (Z.rad v) = _
    rw [Y.endRadius,hv,max_self,two_mul]
  have low' : D (l X.origin) (m Y.origin) = L := origin_link X Y Z
  have high' : D (l X.tip) (m Y.tip) = 2*L := tip_link X Y Z _
  rw [full,low,high,low',high'] at all
  apply all.change <;> push_cast <;> ring

def thirdReq (E : Piece A (2*L)) (D : Piece B L)
    (R : A → A → Prop) (S : B → B → Prop) (x y : A ⊕ B) :=
  lifted Sum.inl R x y ∨ lifted Sum.inr S x y ∨
    pair (.inl E.origin) (.inr D.origin) x y

theorem third_layout (E : Piece A (2*L)) (D : Piece B L) (z : A)
    (a : Layout E.d R Set.univ M G) (b : Layout D.d S Set.univ N H) :
    Layout (thirdPiece E D z).d (thirdReq E D R S) Set.univ
      (M + N + L) (G + H + 2*L) := by
  let d := (thirdPiece E D z).d
  let Q := thirdReq E D R S
  let l : A → A ⊕ B := Sum.inl
  let r : B → A ⊕ B := Sum.inr
  have left := a.embed (D := d) (Q := Q) l (fun _ _ h => Sum.inl.inj h)
    (fun _ _ => rfl) (fun x y h => .inl ⟨x,y,h,rfl,rfl⟩)
  have right := b.embed (D := d) (Q := Q) r (fun _ _ h => Sum.inr.inj h)
    (fun _ _ => rfl) (fun x y h => .inr (.inl ⟨x,y,h,rfl,rfl⟩))
  have dis : Disjoint (l '' Set.univ) (r '' Set.univ) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨y,_,e⟩; cases e
  have full : l '' Set.univ ∪ r '' Set.univ = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (x|y)
    · exact .inl ⟨x,trivial,rfl⟩
    · exact .inr ⟨y,trivial,rfl⟩
  have result := left.link right dis ⟨z,trivial,rfl⟩ ⟨D.tip,trivial,rfl⟩
    ⟨E.origin,trivial,rfl⟩ ⟨D.origin,trivial,rfl⟩ (Or.inr (Or.inr ⟨rfl,rfl⟩))
  have low : d (l z) (r D.tip) = L := cheap_third E D z
  have high : d (l E.origin) (r D.origin) = 2*L :=
    ((thirdPiece E D z).comm _ _).trans (third_at_origin E D z _)
  rw [full,low,high] at result
  push_cast at result
  exact result

end OrdinalMST.Priority.Arms
end
