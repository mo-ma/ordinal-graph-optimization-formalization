import OrdinalMST.Priority.Rule
import Mathlib.Data.Prod.Lex

/-! # Integer lengths and tie breaking on a block of sites -/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical
variable {V : Type*}

structure Table (V : Type*) where
  d : V → V → ℕ
  tag : V → V → ℕ

variable {S : Finset V} {g : Table V} {L : ℕ} {p : V → V → ℕ}

def key (g : Table V) (p : V → V → ℕ) (x y : V) :=
  toLex (g.d x y, toLex (g.tag x y, p x y))

structure On (g : Table V) (S : Finset V) (L : ℕ) : Prop where
  zero : ∀ {x}, x ∈ S → g.d x x = 0
  sym : ∀ {x y}, x ∈ S → y ∈ S → g.d x y = g.d y x
  tags : ∀ {x y}, x ∈ S → y ∈ S → g.tag x y = g.tag y x
  tri : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S → g.d x z ≤ g.d x y + g.d y z
  diam : ∀ {x y}, x ∈ S → y ∈ S → g.d x y ≤ L

theorem key_injective (hp : Fixed p) {x y u v : V} (hxy : x ≠ y) (huv : u ≠ v)
    (he : key g p x y = key g p u v) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  apply hp.distinct hxy huv
  exact congrArg (fun k : Lex (ℕ × Lex (ℕ × ℕ)) => (ofLex (ofLex k).2).2) he

theorem key_lt {x y u v : V} (h : g.d x y < g.d u v ∨
    (g.d x y = g.d u v ∧ g.tag x y < g.tag u v)) : key g p x y < key g p u v :=
  Prod.Lex.lt_iff.mpr (h.imp_right fun a => ⟨a.1, Prod.Lex.lt_iff.mpr (.inl a.2)⟩)

variable [PseudoMetricSpace V]

/-- Every internal edge precedes all exits at either endpoint. -/
def Closed (S : Finset V) : Prop :=
  ∀ {x y z}, x ∈ S → y ∈ S → z ∉ S → x ≠ y → dist x y < dist x z

/-- The realized metric preserves the complete local order, including ties
broken first by the table tag and finally by the fixed priority. -/
structure Realizes (g : Table V) (p : V → V → ℕ) (S : Finset V) (δ : ℝ) : Prop where
  low : ∀ {x y}, x ∈ S → y ∈ S → (g.d x y : ℝ) ≤ dist x y
  high : ∀ {x y}, x ∈ S → y ∈ S → dist x y ≤ g.d x y + δ
  row : ∀ {x y z}, x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z →
    key g p x y < key g p x z → dist x y < dist x z

theorem Realizes.restrict {δ : ℝ} {f : Table V} {T : Finset V}
    (h : Realizes g p S δ) (hs : T ⊆ S)
    (hd : ∀ {x y}, x ∈ T → y ∈ T → g.d x y = f.d x y)
    (ht : ∀ {x y}, x ∈ T → y ∈ T → g.tag x y = f.tag x y) : Realizes f p T δ where
  low hx hy := by rw [← hd hx hy]; exact h.low (hs hx) (hs hy)
  high hx hy := by rw [← hd hx hy]; exact h.high (hs hx) (hs hy)
  row hx hy hz a b lt := h.row (hs hx) (hs hy) (hs hz) a b (by
    unfold key; rw [hd hx hy, hd hx hz, ht hx hy, ht hx hz]; exact lt)

end OrdinalMST.Priority
end
