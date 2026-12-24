import OrdinalMST.Priority.Force.Run

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

structure Tags (t : Matrix A) (k : ℕ) : Prop where
  sym : ∀ x y, t x y = t y x
  small : ∀ x y, t x y < k

theorem Tags.up {t : Matrix A} {k n} (h : Tags t k) (l : k ≤ n) :
    Tags t n := ⟨h.sym,fun x y => (h.small x y).trans_le l⟩

/-- At the expensive end, the designated cheap copy is last. -/
structure Front (X : Piece A L) (u : A) (t : Matrix A) (w : A → ℕ) : Prop where
  far : X.rad u = L
  cheap : w u < w X.origin
  last : ∀ x, x ≠ X.origin → X.rad u = X.d u x → t u x < t u X.origin

theorem Front.ne {X : Piece A L} {u : A} {t : Matrix A} {w : A → ℕ}
    (h : Front X u t w) : u ≠ X.origin := fun eq => h.cheap.ne (congrArg w eq)

/-- The first tip link, the second tip link, and then the remaining
links in order of decreasing number of designated cheap ends. -/
def linkTag (u o : A) (v q : B) (x : A) (y : B) : ℕ :=
  if x = u ∧ y = v then 0 else if x = o ∧ y = q then 1
  else if x = o ∨ y = q then 2 else 3

def leftTag (X : Piece A L) (Y : Piece B L) (k : ℕ) (x : A) (y : B) :=
  k + 2 * linkTag X.tip X.origin Y.tip Y.origin x y

def rightTag (Y : Piece B L) (Z : Piece C L) (v : C) (k : ℕ) (y : B) (z : C) :=
  if y = Y.tip ∧ z = v then k+1 else k + 8 + linkTag Y.tip Y.origin v Z.origin y z

def outerTag (X : Piece A L) (Z : Piece C L) (k : ℕ) (x : A) (z : C) :=
  k + 12 + if x = X.tip ∧ z = Z.tip then 1 else 0

def lineTag (X : Piece A L) (Y : Piece B L) (Z : Piece C L) (v : C)
    (s : Matrix A) (t : Matrix B) (p : Matrix C) (k : ℕ) : Matrix (Line A B C)
  | .inl x,.inl y => s x y
  | .inr (.inl x),.inr (.inl y) => t x y
  | .inr (.inr x),.inr (.inr y) => p x y
  | .inl x,.inr (.inl y) | .inr (.inl y),.inl x => leftTag X Y k x y
  | .inr (.inl y),.inr (.inr z) | .inr (.inr z),.inr (.inl y) => rightTag Y Z v k y z
  | .inl x,.inr (.inr z) | .inr (.inr z),.inl x => outerTag X Z k x z

def lineW (a : A → ℕ) (b : B → ℕ) (c : C → ℕ) : Line A B C → ℕ
  | .inl x => a x
  | .inr (.inl y) => b y
  | .inr (.inr z) => c z

variable {X : Piece A L} {Y : Piece B L} {Z : Piece C L} {v : C}
  {s : Matrix A} {t : Matrix B} {p : Matrix C} {k : ℕ}
  {a : A → ℕ} {b : B → ℕ} {c : C → ℕ} {r : Matrix (Line A B C)}

structure Good (X : Piece A L) (Y : Piece B L) (Z : Piece C L) (v : C)
    (s : Matrix A) (t : Matrix B) (p : Matrix C) (k : ℕ)
    (a : A → ℕ) (b : B → ℕ) (c : C → ℕ) : Prop where
  pos : 0 < L
  sx : Tags s k
  sy : Tags t k
  sz : Tags p k
  fx : Front X X.tip s a
  fy : Front Y Y.tip t b
  fz : Front Z v p c
  xy : a X.tip < b Y.origin
  yx : b Y.tip < a X.origin
  yz : b Y.tip < c Z.origin
  zy : c v < b Y.origin

variable (G : Good X Y Z v s t p k a b c)
include G

theorem Good.tags : Tags (lineTag X Y Z v s t p k) (k + 14) where
  sym := by
    rintro (x|x|x) (y|y|y) <;> first | rfl | exact G.sx.sym _ _ | exact G.sy.sym _ _ | exact G.sz.sym _ _
  small := by
    rintro (x|x|x) (y|y|y) <;> simp only [lineTag,leftTag,rightTag,outerTag,linkTag]
    · exact (G.sx.small _ _).trans_le (by omega)
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · exact (G.sy.small _ _).trans_le (by omega)
    · split_ifs <;> omega
    · split_ifs <;> omega
    · split_ifs <;> omega
    · exact (G.sz.small _ _).trans_le (by omega)

/-- Edges that may occur among predecessors of an inter-arm tip bridge. -/
def early (X : Piece A L) (Y : Piece B L) (Z : Piece C L) (v : C)
    (s : Matrix A) (t : Matrix B) (p : Matrix C) (k : ℕ) (x y : Line A B C) :=
  lineDist X Y Z x y < 2*L ∨
    lineDist X Y Z x y = 2*L ∧ lineTag X Y Z v s t p k x y < k+8

theorem Good.rev {i j} (h : early X Y Z v s t p k i j) : early X Y Z v s t p k j i := by
  unfold early; rw [line_comm X Y Z j i,G.tags.sym j i]; exact h


end OrdinalMST.Priority.Arms.Force
end
