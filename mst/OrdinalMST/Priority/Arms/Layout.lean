import OrdinalMST.Priority.Accounting
import OrdinalMST.Priority.Arms.Line
import OrdinalMST.Priority.Arms.Costs

/-! # Accounting for a prescribed set of expensive pairs

A layout starts at singleton sites. Each join names a comparison pair
and an expensive pair between the two subtrees. The latter belongs to
the relation R. A separate lemma handles arbitrary copies of each site.
-/
noncomputable section
namespace OrdinalMST.Priority.Arms

variable {A B : Type} {d : A → A → ℕ} {R : A → A → Prop}
  {S T : Set A} {M G : ℝ}

inductive Layout (d : A → A → ℕ) (R : A → A → Prop) : Set A → ℝ → ℝ → Prop where
  | one (x : A) : Layout d R {x} 0 0
  | link {S T : Set A} {M N G H : ℝ} {a b u v : A} :
      Layout d R S M G → Layout d R T N H → Disjoint S T →
      a ∈ S → b ∈ T → u ∈ S → v ∈ T → R u v →
      Layout d R (S ∪ T) (M + N + d a b) (G + H + d u v)

theorem Layout.embed {D : B → B → ℕ} {Q : B → B → Prop}
    (t : Layout d R S M G) (f : A → B) (inj : Function.Injective f)
    (iso : ∀ x y, D (f x) (f y) = d x y)
    (sub : ∀ x y, R x y → Q (f x) (f y)) :
    Layout D Q (f '' S) M G := by
  induction t with
  | one x => rw [Set.image_singleton]; exact .one _
  | @link S T _ _ _ _ a b u v _ _ dis ha hb hu hv e l r =>
    rw [Set.image_union,← iso a b,← iso u v]
    refine .link l r ?_ (Set.mem_image_of_mem f ha) (Set.mem_image_of_mem f hb)
      (Set.mem_image_of_mem f hu) (Set.mem_image_of_mem f hv) (sub _ _ e)
    exact Set.disjoint_image_of_injective inj dis

theorem Layout.scale (t : Layout d R S M G) (k : ℕ) :
    Layout (fun x y => k * d x y) R S (k * M) (k * G) := by
  induction t with
  | one x => simp only [mul_zero]; exact .one _
  | link _ _ dis ha hb hu hv e l r =>
    simp only [mul_add,← Nat.cast_mul]
    exact .link l r dis ha hb hu hv e

theorem Layout.change (t : Layout d R S M G) {N H : ℝ} (m : M = N) (g : G = H) :
    Layout d R S N H := m ▸ g ▸ t

/-- A finite block with prescribed expensive connections. -/
structure Design (b : Cost) where
  Site : Type
  finite : Fintype Site
  L : ℕ
  pos : 0 < L
  space : Piece Site L
  need : Site → Site → Prop
  layout : Layout space.d need Set.univ (L * b.M) (L * selected b)

def Piece.scale {L : ℕ} (P : Piece A L) (k : ℕ) : Piece A (k*L) where
  d x y := k * P.d x y
  origin := P.origin
  tip := P.tip
  zero x := by rw [P.zero, Nat.mul_zero]
  comm x y := by rw [P.comm]
  tri x y z := by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k (P.tri x y z)
  bound x y := Nat.mul_le_mul_left k (P.bound x y)
  span := by rw [P.span]

end OrdinalMST.Priority.Arms
end
