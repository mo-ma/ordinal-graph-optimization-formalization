import OrdinalMST.Priority.Force.SeedStep

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

/- The cheap pair is z,u. Its seed endpoint z is the chosen center.
The bridge copy q is distinct from the ordinary seed origin. -/
def portTag (E : Piece A (2*L)) (D : Piece B L) (z : A) (u : B)
    (k : ℕ) (x : A) (y : B) :=
  k + if x = E.origin ∧ y = D.origin then 0
      else if x = z then (if y = u then 1 else if y = D.origin then 3 else 2)
      else if x = E.tip ∧ y = D.origin then 5 else 4

def hubTag (E : Piece A (2*L)) (D : Piece B L) (z : A) (u : B)
    (s : Matrix A) (t : Matrix B) (k : ℕ) : Matrix (A ⊕ B)
  | .inl x,.inl y => s x y
  | .inr x,.inr y => t x y
  | .inl x,.inr y | .inr y,.inl x => portTag E D z u k x y

structure Hub (E : Piece A (2*L)) (D : Piece B L) (z q : A) (u : B)
    (s : Matrix A) (t : Matrix B) (k : ℕ) (a : A → ℕ) (b : B → ℕ) (low : Bool) : Prop where
  pos : 0 < L
  center : ∀ x, E.d x z ≤ L
  same : ∀ x, E.d q x = E.d E.origin x
  diff : q ≠ E.origin
  near : D.d u D.tip = 0
  sx : Tags s k
  sy : Tags t k
  level : a E.tip < b D.origin
  win : ∀ x y : A ⊕ B, x ≠ y → x ≠ .inl z → x ≠ .inr u → y ≠ .inl z → y ≠ .inr u →
    price low (Sum.elim a b x) (Sum.elim a b y) < price low (a z) (b u)

variable {E : Piece A (2*L)} {D : Piece B L} {z q : A} {u : B}
  {s : Matrix A} {t : Matrix B} {k : ℕ} {a : A → ℕ} {b : B → ℕ}
  {r : Matrix (A ⊕ B)}

variable (G : Hub E D z q u s t k a b low)
include G

theorem Hub.zo : z ≠ E.origin := by
  intro eq
  have h := G.center E.tip
  rw [eq,E.comm,E.span] at h
  have := G.pos
  omega

theorem Hub.zt : z ≠ E.tip := by
  intro eq
  have h := G.center E.origin
  rw [eq,E.span] at h
  have := G.pos
  omega

theorem Hub.quiet : q ≠ E.tip := by
  intro eq
  have h := G.same E.tip
  rw [eq,E.span,E.zero] at h
  have := G.pos
  omega

theorem Hub.qz : q ≠ z := by
  intro eq
  have h := G.center E.tip
  rw [← eq,E.comm,G.same,E.span] at h
  have := G.pos
  omega

theorem Hub.uo : u ≠ D.origin := by
  intro eq
  have h := G.near
  rw [eq,D.span] at h
  exact G.pos.ne' h

theorem Hub.toNe : E.tip ≠ E.origin := by
  intro eq
  have h := E.span
  rw [eq,E.zero] at h
  have := G.pos
  omega

theorem Hub.tags : Tags (hubTag E D z u s t k) (k+6) where
  sym := by
    rintro (x|x) (y|y) <;> first | rfl | exact G.sx.sym _ _ | exact G.sy.sym _ _
  small := by
    rintro (x|x) (y|y) <;> simp only [hubTag,portTag]
    · exact (G.sx.small _ _).trans_le (by omega)
    · split_ifs <;> omega
    · split_ifs <;> omega
    · exact (G.sy.small _ _).trans_le (by omega)

theorem Hub.front : Front (thirdPiece E D z) (.inl E.tip) (hubTag E D z u s t k) (Sum.elim a b) where
  far := (seed_ports E D z G.center D.origin).2
  cheap := G.level
  last := by
    rintro (x|x) ne _
    · simp [thirdPiece,hubTag,portTag,G.toNe,G.zt.symm]
      have := G.sx.small E.tip x
      omega
    · have hn : x ≠ D.origin := fun h => ne (congrArg Sum.inr h)
      simp [thirdPiece,hubTag,portTag,G.toNe,G.zt.symm,hn]

variable (h : Run (thirdDist E D z) (hubTag E D z u s t k) (Sum.elim a b) low r)
include h

theorem Hub.sealE : Sealed r Sum.inl := by
  rintro x y (z'|j) ne out
  · exact (out ⟨z',rfl⟩).elim
  apply h.tie (fun e => ne (Sum.inl.inj e)) (by simp)
  · exact internal_smaller E D z G.center _ _ _
  · exact (G.sx.small x y).trans_le (Nat.le_add_right _ _)

theorem Hub.sealD : Sealed r Sum.inr := by
  rintro x y (i|z') ne out
  · apply h.tie (fun e => ne (Sum.inr.inj e)) (by simp)
    · simp only [thirdDist]
      have := D.bound x y
      omega
    · exact (G.sy.small x y).trans_le (Nat.le_add_right _ _)
  · exact (out ⟨z',rfl⟩).elim

theorem Hub.beforeQ {x} (ne : Sum.inl z ≠ x) :
    r (.inl z) x < r (.inl q) (.inr D.origin) := by
  have mid : r (.inl z) (.inr D.origin) < r (.inl q) (.inr D.origin) := by
    rw [h.sym (.inl z),h.sym (.inl q)]
    apply h.tie (by simp) (by simp)
    · rw [third_at_origin,third_at_origin]
    · simp [hubTag,portTag,G.zo,G.diff,G.qz,G.uo.symm,G.quiet]
  rcases x with i|j
  · exact (G.sealE h z i (.inr D.origin) (fun e => ne (congrArg Sum.inl e)) (by simp)).trans mid
  by_cases eq : j = D.origin
  · rwa [eq]
  apply lt_trans _ mid
  apply h.tie (by simp) (by simp)
  · rw [thirdDist,thirdDist,D.span]; omega
  · simp [hubTag,portTag,G.zo,G.uo.symm,eq]
    split <;> omega

end OrdinalMST.Priority.Arms.Force
end
