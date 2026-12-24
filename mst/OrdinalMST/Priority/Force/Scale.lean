import OrdinalMST.Priority.Force.SeedStep

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}
variable {X : Piece A L} {R : Rel A} {t : Matrix A} {free : Bool → A → Prop}

theorem Flexible.restrict {sub : Bool → A → Prop} (h : Flexible X R t free)
    (smaller : ∀ l x, sub l x → free l x) : Flexible X R t sub := by
  intro low u o lt
  obtain ⟨w,hw⟩ := h low u o lt
  exact ⟨w,fun a ha => hw a (fun x hx => ha x (fun f => hx (smaller _ _ f)))⟩

theorem Flexible.notOrigin (h : Flexible X R t free) : ¬free low X.origin := by
  intro f
  obtain ⟨w,hw⟩ := h low 0 1 (by decide)
  have h1 := (hw (fun x => if x = X.origin then 0 else w x)
    (fun x hx => if_neg (fun (eq : x = X.origin) => hx (eq.symm ▸ f)))).base
  simp at h1

theorem Play.scale {a : A → ℕ} {u o k : ℕ} (h : Play X R t low u o a) (pos : 0 < k) :
    Play (X.scale k) R t low u o a := by
  refine ⟨⟨(X.scale k).endRadius,h.front.cheap,?_⟩,h.tip,h.base,h.works.scale pos⟩
  intro x ne eq
  exact h.front.last x ne (Nat.eq_of_mul_eq_mul_left pos eq)

theorem Flexible.scale {k : ℕ} (h : Flexible X R t free) (pos : 0 < k) :
    Flexible (X.scale k) R t free := by
  intro low u o lt
  obtain ⟨w,hw⟩ := h low u o lt
  exact ⟨w,fun a ha => (hw a ha).scale pos⟩

def resize (P : Piece A L) (k n : ℕ) (eq : k * L = n) : Piece A n where
  d := (P.scale k).d
  origin := P.origin
  tip := P.tip
  zero := (P.scale k).zero
  comm := (P.scale k).comm
  tri := (P.scale k).tri
  bound x y := ((P.scale k).bound x y).trans_eq eq
  span := (P.scale k).span.trans eq

theorem Flexible.resize {k n : ℕ} (h : Flexible X R t free) (pos : 0 < k) (eq : k*L = n) :
    Flexible (Force.resize X k n eq) R t free := by
  subst n
  exact h.scale pos

def Cover.resize {Y : Piece B L} {S : Rel B} (c : Cover X R Y S)
    (k n : ℕ) (eq : k*L = n) :
    Cover (Force.resize X k n eq) R (Force.resize Y k n eq) S := by
  exact ⟨c.f,c.onto,c.origin,c.tip,fun i j => congrArg (k * ·) (c.dist i j),c.need⟩

theorem ceiling [Fintype A] (f : A → ℕ) : ∃ J, ∀ i, f i < J := by
  refine ⟨Finset.univ.sup f + 1,fun i => Nat.lt_succ_of_le ?_⟩
  exact Finset.le_sup (f := f) (Finset.mem_univ i)

end OrdinalMST.Priority.Arms.Force
end
