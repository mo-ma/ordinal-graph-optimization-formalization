import Mathlib.Data.Nat.Basic

/-! # Metric geometry of three consecutive blocks

Lengths are integer multiples of a common unit. For consecutive
blocks the crossing length is L plus the larger radius. For the
two outer blocks it is 2L plus both radii. These formulas suffice
for both the seed and the individual arms.
-/
namespace OrdinalMST.Priority.Arms

structure Piece (A : Type) (L : ℕ) where
  d : A → A → ℕ
  origin : A
  tip : A
  zero : ∀ x, d x x = 0
  comm : ∀ x y, d x y = d y x
  tri : ∀ x y z, d x z ≤ d x y + d y z
  bound : ∀ x y, d x y ≤ L
  span : d origin tip = L

variable {A B C : Type} {L : ℕ}

def Piece.rad (P : Piece A L) (x : A) := P.d x P.origin

theorem Piece.radius (P : Piece A L) (x : A) : P.d x P.origin ≤ L := P.bound _ _
theorem Piece.endRadius (P : Piece A L) : P.rad P.tip = L :=
  (P.comm _ _).trans P.span

abbrev Line (A B C : Type) := A ⊕ (B ⊕ C)
variable (X : Piece A L) (Y : Piece B L) (Z : Piece C L)

def lineDist : Line A B C → Line A B C → ℕ
  | .inl x, .inl y => X.d x y
  | .inr (.inl x), .inr (.inl y) => Y.d x y
  | .inr (.inr x), .inr (.inr y) => Z.d x y
  | .inl x, .inr (.inl y) => L + max (X.rad x) (Y.rad y)
  | .inr (.inl y), .inl x => L + max (X.rad x) (Y.rad y)
  | .inr (.inl y), .inr (.inr z) => L + max (Y.rad y) (Z.rad z)
  | .inr (.inr z), .inr (.inl y) => L + max (Y.rad y) (Z.rad z)
  | .inl x, .inr (.inr z) => 2 * L + X.rad x + Z.rad z
  | .inr (.inr z), .inl x => 2 * L + X.rad x + Z.rad z

theorem line_triangle : ∀ x y z, lineDist X Y Z x z ≤ lineDist X Y Z x y + lineDist X Y Z y z
  | (.inl x), (.inl y), (.inl z) => X.tri x y z
  | (.inl x), (.inl y), (.inr (.inl z)) => by
    simp only [lineDist, Piece.rad]
    have := X.tri x y X.origin
    omega
  | (.inl x), (.inl y), (.inr (.inr z)) => by
    simp only [lineDist, Piece.rad]
    have := X.tri x y X.origin
    omega
  | (.inl x), (.inr (.inl y)), (.inl z) => by
    simp only [lineDist, Piece.rad]
    have := X.bound x z
    omega
  | (.inl x), (.inr (.inl y)), (.inr (.inl z)) => by
    simp only [lineDist, Piece.rad]
    have := Y.tri z y Y.origin
    have := Y.comm z y
    omega
  | (.inl x), (.inr (.inl y)), (.inr (.inr z)) => by
    simp only [lineDist, Piece.rad]
    have := X.radius x
    have := Z.radius z
    omega
  | (.inl x), (.inr (.inr y)), (.inl z) => by
    simp only [lineDist, Piece.rad]
    have := X.bound x z
    omega
  | (.inl x), (.inr (.inr y)), (.inr (.inl z)) => by
    simp only [lineDist, Piece.rad]
    have := X.radius x
    have := Y.radius z
    omega
  | (.inl x), (.inr (.inr y)), (.inr (.inr z)) => by
    simp only [lineDist, Piece.rad]
    have := Z.tri z y Z.origin
    have := Z.comm z y
    omega
  | (.inr (.inl x)), (.inl y), (.inl z) => by
    simp only [lineDist, Piece.rad]
    have := X.tri z y X.origin
    have := X.comm z y
    omega
  | (.inr (.inl x)), (.inl y), (.inr (.inl z)) => by
    simp only [lineDist, Piece.rad]
    have := Y.bound x z
    omega
  | (.inr (.inl x)), (.inl y), (.inr (.inr z)) => by
    simp only [lineDist, Piece.rad]
    have := Y.radius x
    have := Z.radius z
    omega
  | (.inr (.inl x)), (.inr (.inl y)), (.inl z) => by
    simp only [lineDist, Piece.rad]
    have := Y.tri x y Y.origin
    omega
  | (.inr (.inl x)), (.inr (.inl y)), (.inr (.inl z)) => Y.tri x y z
  | (.inr (.inl x)), (.inr (.inl y)), (.inr (.inr z)) => by
    simp only [lineDist, Piece.rad]
    have := Y.tri x y Y.origin
    omega
  | (.inr (.inl x)), (.inr (.inr y)), (.inl z) => by
    simp only [lineDist, Piece.rad]
    have := Y.radius x
    have := X.radius z
    omega
  | (.inr (.inl x)), (.inr (.inr y)), (.inr (.inl z)) => by
    simp only [lineDist, Piece.rad]
    have := Y.bound x z
    omega
  | (.inr (.inl x)), (.inr (.inr y)), (.inr (.inr z)) => by
    simp only [lineDist, Piece.rad]
    have := Z.tri z y Z.origin
    have := Z.comm z y
    omega
  | (.inr (.inr x)), (.inl y), (.inl z) => by
    simp only [lineDist, Piece.rad]
    have := X.tri z y X.origin
    have := X.comm z y
    omega
  | (.inr (.inr x)), (.inl y), (.inr (.inl z)) => by
    simp only [lineDist, Piece.rad]
    have := Z.radius x
    have := Y.radius z
    omega
  | (.inr (.inr x)), (.inl y), (.inr (.inr z)) => by
    simp only [lineDist, Piece.rad]
    have := Z.bound x z
    omega
  | (.inr (.inr x)), (.inr (.inl y)), (.inl z) => by
    simp only [lineDist, Piece.rad]
    have := Z.radius x
    have := X.radius z
    omega
  | (.inr (.inr x)), (.inr (.inl y)), (.inr (.inl z)) => by
    simp only [lineDist, Piece.rad]
    have := Y.tri z y Y.origin
    have := Y.comm z y
    omega
  | (.inr (.inr x)), (.inr (.inl y)), (.inr (.inr z)) => by
    simp only [lineDist, Piece.rad]
    have := Z.bound x z
    omega
  | (.inr (.inr x)), (.inr (.inr y)), (.inl z) => by
    simp only [lineDist, Piece.rad]
    have := Z.tri x y Z.origin
    omega
  | (.inr (.inr x)), (.inr (.inr y)), (.inr (.inl z)) => by
    simp only [lineDist, Piece.rad]
    have := Z.tri x y Z.origin
    omega
  | (.inr (.inr x)), (.inr (.inr y)), (.inr (.inr z)) => Z.tri x y z

def middle (Y : Piece B L) : Line A B C := .inr (.inl Y.origin)

theorem line_center : ∀ x, lineDist X Y Z x (middle Y) ≤ 2 * L
  | .inl x => by
    simp only [lineDist,middle,Piece.rad,Y.zero]
    have := X.radius x
    omega
  | .inr (.inl y) => by
    simp only [lineDist,middle]
    have := Y.radius y
    omega
  | .inr (.inr z) => by
    simp only [lineDist,middle,Piece.rad,Y.zero]
    have := Z.radius z
    omega

theorem line_comm (x y) : lineDist X Y Z x y = lineDist X Y Z y x := by
  rcases x with x|x|x <;> rcases y with y|y|y <;> first
    | rfl
    | exact X.comm _ _
    | exact Y.comm _ _
    | exact Z.comm _ _

def line : Piece (Line A B C) (4 * L) where
  d := lineDist X Y Z
  origin := .inl X.tip
  tip := .inr (.inr Z.tip)
  zero := by
    intro x
    rcases x with x|x|x
    · exact X.zero x
    · exact Y.zero x
    · exact Z.zero x
  comm := line_comm X Y Z
  tri := line_triangle X Y Z
  bound x y := by
    have h := line_triangle X Y Z x (middle Y) y
    rw [line_comm X Y Z (middle Y) y] at h
    have := line_center X Y Z x
    have := line_center X Y Z y
    omega
  span := by
    simp only [lineDist,X.endRadius,Z.endRadius]; omega

theorem tip_link (y : B) :
    lineDist X Y Z (.inl X.tip) (.inr (.inl y)) = 2*L := by
  rw [lineDist, X.endRadius]
  unfold Piece.rad
  have := Y.radius y
  omega

theorem origin_link :
    lineDist X Y Z (.inl X.origin) (.inr (.inl Y.origin)) = L := by
  simp [lineDist,Piece.rad,X.zero,Y.zero]

end OrdinalMST.Priority.Arms
