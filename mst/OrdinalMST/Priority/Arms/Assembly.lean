import OrdinalMST.Priority.Arms.Seed
import OrdinalMST.Priority.Arms.Bridges

/-! # The finite five-arm designs at every depth

Use common integer units so that the half-scale block and the seed
both have integral distances. No rounding is involved.
-/
noncomputable section
namespace OrdinalMST.Priority.Arms

variable {e b : Cost} {A : Type} {L : ℕ}

private def resize (P : Piece A L) (k n : ℕ) (eq : k * L = n) : Piece A n where
  d := (P.scale k).d
  origin := P.origin
  tip := P.tip
  zero := (P.scale k).zero
  comm := (P.scale k).comm
  tri := (P.scale k).tri
  bound x y := ((P.scale k).bound x y).trans_eq eq
  span := (P.scale k).span.trans eq

def combine (E : Design e) (z : E.Site) (B : Design b) : Design (assemble e b) := by
  letI := E.finite
  letI := B.finite
  let t := E.L * B.L
  let half := B.space.scale E.L
  let full := half.scale 2
  let base := resize E.space (2 * B.L) (2 * t) (by unfold t; ring)
  let W := thirdPiece base half z
  let arm := line full full W
  let U := thirdReq base half E.need B.need
  let R := lineReq full full (Sum.inl base.tip : E.Site ⊕ B.Site) B.need B.need U
  refine ⟨Fin 5 × Line B.Site B.Site (E.Site ⊕ B.Site),inferInstance,
    12 * (2 * t), Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos E.pos B.pos)),
    five arm, fiveReq arm R, ?_⟩
  have small : Layout half.d B.need Set.univ (t * b.M) (t * selected b) := by
    apply (B.layout.scale E.L).change <;> unfold t <;> push_cast <;> ring
  have big : Layout full.d B.need Set.univ (2*t*b.M) (2*t*selected b) := by
    apply (small.scale 2).change <;> push_cast <;> ring
  have seedL : Layout base.d E.need Set.univ (2*t*e.M) (2*t*selected e) := by
    apply (E.layout.scale (2*B.L)).change <;> unfold t <;> push_cast <;> ring
  have thirdL := third_layout base half z seedL small
  have tip : W.rad (.inl base.tip) = 2 * t :=
    (W.comm _ _).trans (third_at_origin base half z base.tip)
  have one := line_layout full full W (.inl base.tip) tip big big thirdL
  have all := five_layout arm one
  apply all.change <;> unfold t <;> simp only [selected,assemble,third] <;> push_cast <;> ring

/-- Input h means h+1 seed rounds. This ensures that a center is present. -/
def design (h : ℕ) : (j : ℕ) → Design (block (h+1) j)
  | 0 => triple (seedDesign h)
  | j+1 => combine (triple (seedDesign h)) (center h) (design h j)

end OrdinalMST.Priority.Arms
end
