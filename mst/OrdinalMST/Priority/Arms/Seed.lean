import OrdinalMST.Priority.Arms.Links
import Mathlib.Data.Fintype.Sum

/-! # Starting blocks and their centers -/
noncomputable section
namespace OrdinalMST.Priority.Arms

def unitPair : Piece Bool 1 where
  d x y := if x = y then 0 else 1
  origin := false
  tip := true
  zero := by decide
  comm := by decide
  tri := by decide
  bound := by decide
  span := by decide

def initial : Design (seed 0) where
  Site := Bool
  finite := inferInstance
  space := unitPair
  L := 1
  pos := by decide
  need := pair false true
  layout := by
    have dis : Disjoint ({false} : Set Bool) {true} := by simp
    have eq : ({false} : Set Bool) ∪ {true} = Set.univ := by
      apply Set.eq_univ_of_forall; intro x; cases x <;> simp
    have b := Layout.link (d := unitPair.d) (R := pair false true) (.one false) (.one true)
      (a := false) (b := true) (u := false) (v := true) dis rfl rfl rfl rfl ⟨rfl,rfl⟩
    rw [eq] at b
    apply b.change <;> norm_num [selected,seed,unitPair]

def triple {h} (b : Design (seed h)) : Design (seed (h+1)) where
  Site := Line b.Site b.Site b.Site
  finite := by letI := b.finite; exact inferInstance
  L := 4*b.L
  pos := Nat.mul_pos (by decide) b.pos
  space := line b.space b.space b.space
  need := lineReq b.space b.space b.space.tip b.need b.need b.need
  layout := by
    have t := line_layout b.space b.space b.space b.space.tip b.space.endRadius
      b.layout b.layout b.layout
    apply t.change <;> rw [seed] <;> simp only [selected] <;> push_cast <;> ring

def seedDesign : (h : ℕ) → Design (seed h)
  | 0 => initial
  | h+1 => triple (seedDesign h)

/-- One further triple step always produces a centered seed. -/
def center (h : ℕ) : (triple (seedDesign h)).Site :=
  middle (seedDesign h).space

theorem centered (h : ℕ) (x : (triple (seedDesign h)).Site) :
    2 * (triple (seedDesign h)).space.d x (center h) ≤ (triple (seedDesign h)).L := by
  let b := seedDesign h
  change 2 * lineDist b.space b.space b.space x (middle b.space) ≤ 4 * b.L
  have := line_center b.space b.space b.space x
  omega

end OrdinalMST.Priority.Arms
end
