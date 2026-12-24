import OrdinalMST.Priority.Force.Cover
import OrdinalMST.Priority.Force.Bounds

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

/-- Ordinary labels at the two marked sites. Each is assigned the
requested level. The extra labels can later serve as special copies. -/
structure Play (X : Piece A L) (R : Rel A) (s : Matrix A)
    (low : Bool) (u o : ℕ) (w : A → ℕ) : Prop where
  front : Front X X.tip s w
  tip : w X.tip = u
  base : w X.origin = o
  works : Works X.d s w low R

def Flexible (X : Piece A L) (R : Rel A) (s : Matrix A) (free : Bool → A → Prop) :=
  ∀ (low : Bool) (u o : ℕ), u < o →
    ∃ w : A → ℕ, ∀ a : A → ℕ, (∀ x, ¬free low x → a x = w x) → Play X R s low u o a

structure SeedData {e : Cost} (D : Design e) where
  Lab : Type
  finite : Fintype Lab
  X : Piece Lab D.L
  R : Rel Lab
  cov : Cover X R D.space D.need
  free : Lab → Prop
  spare : ∀ i, ∃ x, cov.f x = i ∧ free x
  s : Matrix Lab
  k : ℕ
  tags : Tags s k
  flex : Flexible X R s (fun _ => free)

abbrev Pair := Bool × Bool

def pairSpace : Piece Pair 1 where
  d x y := unitPair.d x.1 y.1
  origin := (false,false)
  tip := (true,false)
  zero _ := unitPair.zero _
  comm _ _ := unitPair.comm _ _
  tri _ _ _ := unitPair.tri _ _ _
  bound _ _ := unitPair.bound _ _
  span := unitPair.span

def pairTag (x y : Pair) : ℕ :=
  if (x = (false,true) ∧ y = (true,false)) ∨ (y = (false,true) ∧ x = (true,false)) then 0
  else if (x = (false,false) ∧ y = (true,true)) ∨ (y = (false,false) ∧ x = (true,true)) then 2 else 1

def pairNeed := pair (false,true) (true,false)

theorem pairFlex : Flexible pairSpace pairNeed pairTag (fun _ x => x.2 = true) := by
  intro low u o lt
  refine ⟨fun x => if x.1 then u else o,?_⟩
  intro a ha
  have tip : a pairSpace.tip = u := ha _ Bool.false_ne_true
  have base : a pairSpace.origin = o := ha _ Bool.false_ne_true
  refine ⟨⟨pairSpace.endRadius,by rw [tip,base]; exact lt,by decide⟩,tip,base,?_⟩
  rintro r h _ _ ⟨rfl,rfl⟩
  apply cut (fun x => x.1 = false) rfl (by decide)
  rintro ⟨b,i⟩ ⟨c,j⟩ h1 h2
  change b = false at h1
  change ¬c = false at h2
  subst b
  have hc : c = true := by cases c; exact (h2 rfl).elim; rfl
  subst c
  have c1 : r (false,true) (true,false) < r (false,false) (true,false) := by
    rw [h.sym (false,true),h.sym (false,false)]
    exact h.tie (by decide) (by decide) (by decide) (by decide)
  have c2 : r (false,true) (true,false) < r (false,true) (true,true) :=
    h.tie (by decide) (by decide) (by decide) (by decide)
  cases i <;> cases j
  · exact c1.le
  · -- Give this pair the last tag to exclude it by a comparison at the origin.
    exact c1.le.trans (h.tie (by decide) (by decide) (by decide) (by decide)).le
  · exact le_rfl
  · exact c2.le

def pairData : SeedData initial where
  Lab := Pair
  finite := inferInstance
  X := pairSpace
  R := pairNeed
  cov := ⟨Prod.fst, fun b => ⟨(b,false),rfl⟩,rfl,rfl,fun _ _ => rfl,
    by rintro _ _ ⟨rfl,rfl⟩; exact ⟨(false,true),(true,false),rfl,rfl,rfl,rfl⟩⟩
  free x := x.2 = true
  spare i := ⟨(i,true), rfl, rfl⟩
  s := pairTag
  k := 3
  tags := ⟨by decide,by decide⟩
  flex := pairFlex


end OrdinalMST.Priority.Arms.Force
end
