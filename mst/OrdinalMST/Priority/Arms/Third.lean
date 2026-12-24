import OrdinalMST.Priority.Arms.Line

/-! # The third block of each arm

Combine a centered seed of diameter 2L with a smaller recursive copy
of diameter L. The two ports on the seed and the origin of the small
copy have pairwise distance 2L. The arm uses the seed origin as q,
and its tip as the expensive endpoint of the second link.
-/
namespace OrdinalMST.Priority.Arms
variable {A B : Type} {L : ℕ}
  (E : Piece A (2*L)) (D : Piece B L) (z : A)

def thirdDist : A ⊕ B → A ⊕ B → ℕ
  | .inl x, .inl y => E.d x y
  | .inr x, .inr y => D.d x y
  | .inl x, .inr y => min (2*L) (E.d x z + L + D.d y D.tip)
  | .inr y, .inl x => min (2*L) (E.d x z + L + D.d y D.tip)

theorem third_triangle : ∀ x y w,
    thirdDist E D z x w ≤ thirdDist E D z x y + thirdDist E D z y w := by
  intro x y w
  rcases x with x|x <;> rcases y with y|y <;> rcases w with w|w <;> simp only [thirdDist]
  · exact E.tri x y w
  · have := E.tri x y z; omega
  · have := E.bound x w; omega
  · have := D.tri w y D.tip; rw [D.comm y w]; omega
  · have := E.tri w y z; rw [E.comm y w]; omega
  · have := D.bound x w; omega
  · have := D.tri x y D.tip; omega
  · exact D.tri x y w

theorem third_at_origin (x : A) :
    thirdDist E D z (.inr D.origin) (.inl x) = 2*L := by
  rw [thirdDist,D.span]; omega

def thirdPiece : Piece (A ⊕ B) (2*L) where
  d := thirdDist E D z
  origin := .inr D.origin
  tip := .inl E.origin
  zero := by rintro (x|x); exact E.zero x; exact D.zero x
  comm := by
    rintro (x|x) (y|y) <;> first | rfl | exact E.comm _ _ | exact D.comm _ _
  tri := third_triangle E D z
  bound := by
    rintro (x|x) (y|y) <;> simp only [thirdDist]
    · exact E.bound _ _
    · omega
    · omega
    · have := D.bound x y; omega
  span := third_at_origin E D z _

theorem cheap_third : thirdDist E D z (.inl z) (.inr D.tip) = L := by
  rw [thirdDist,E.zero,D.zero]; omega

theorem internal_smaller (center : ∀ x, E.d x z ≤ L) (x y : A) (w : B) :
    E.d x y ≤ thirdDist E D z (.inl x) (.inr w) := by
  have := E.tri x z y
  have := E.bound x y
  have := center y
  rw [thirdDist]
  have := E.comm y z
  omega

theorem seed_ports (center : ∀ x, E.d x z ≤ L) (y : B) :
    thirdDist E D z (.inl E.origin) (.inr y) = 2*L ∧
    thirdDist E D z (.inl E.tip) (.inr y) = 2*L := by
  have ht := E.tri E.origin z E.tip
  rw [E.span,E.comm z E.tip] at ht
  have := center E.tip
  have := center E.origin
  rw [thirdDist,thirdDist]
  constructor <;> omega

theorem separation (center : ∀ x, E.d x z ≤ L) (w : A ⊕ B)
    (short : (thirdPiece E D z).rad w < 2*L) :
    (thirdPiece E D z).d w (thirdPiece E D z).tip = 2*L := by
  let T := thirdPiece E D z
  change T.d w T.origin < _ at short
  change T.d w T.tip = _
  rw [T.comm] at short ⊢
  rcases w with x|y
  · exact (ne_of_lt short (third_at_origin E D z x)).elim
  · exact (seed_ports E D z center y).1

end OrdinalMST.Priority.Arms
