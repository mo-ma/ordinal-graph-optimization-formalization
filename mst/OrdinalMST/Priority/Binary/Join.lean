import OrdinalMST.Priority.Table

/-! # Joining two equal-diameter blocks

The max formula is a convenient alternative to a capped shortest path.
The cheapest crossing has cost L. All crossings at u or v have cost 2L.
-/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical

variable {V : Type*} {A B : Finset V} {L : ℕ} {p : V → V → ℕ}

/-- Only the binary family needs a diametral partner at every vertex. -/
structure Antipodal (g : Table V) (S : Finset V) (L : ℕ) : Prop extends On g S L where
  far : ∀ {x}, x ∈ S → ∃ y ∈ S, g.d x y = L

variable {S : Finset V} {g : Table V}

structure Last (g : Table V) (p : V → V → ℕ) (S : Finset V) (L : ℕ) (u a : V) : Prop where
  mem : a ∈ S
  ne : u ≠ a
  far : g.d u a = L
  last : ∀ {x}, x ∈ S → u ≠ x → x ≠ a → key g p u x < key g p u a

theorem Antipodal.last (hg : Antipodal g S L) (hp : Fixed p) (hL : 0 < L) {u : V} (hu : u ∈ S) :
    ∃ a, Last g p S L u a := by
  obtain ⟨y,hy,eq⟩ := hg.far hu
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image (key g p u) ⟨y,hy⟩
  have fa : g.d u a = L := by
    apply le_antisymm (hg.diam hu ha)
    by_contra! lt
    exact (hmax y hy).not_gt (key_lt (.inl (lt.trans_eq eq.symm)))
  have ne : u ≠ a := by rintro rfl; rw [hg.zero hu] at fa; omega
  refine ⟨a,ha,ne,fa,fun {x} hx hn hxa => lt_of_le_of_ne (hmax x hx) ?_⟩
  intro e
  rcases key_injective hp hn ne e with h|h
  · exact hxa h.2
  · exact ne h.1

structure Join (p : V → V → ℕ) (L : ℕ) (A B : Finset V) where
  f : Table V
  g : Table V
  left : Antipodal f A L
  right : Antipodal g B L
  dis : Disjoint A B
  u : V
  v : V
  a : V
  b : V
  hu : u ∈ A
  hv : v ∈ B
  ha : Last f p A L u a
  hb : Last g p B L v b
  wins : p u v < p a b
  k : ℕ
  ltag : ∀ x y, f.tag x y < k
  rtag : ∀ x y, g.tag x y < k

namespace Join
variable (j : Join p L A B)

include j in
theorem ne {x y : V} (hx : x ∈ A) (hy : y ∈ B) : x ≠ y :=
  fun eq => Finset.disjoint_left.mp j.dis hx (eq.symm ▸ hy)

include j in
theorem out {y : V} (hy : y ∈ B) : y ∉ A := fun h => j.ne h hy rfl

def cross (x y : V) := L + max (j.f.d x j.a) (j.g.d y j.b)

def badge (x y : V) : ℕ :=
  j.k + if x = j.u ∧ y = j.v then 0 else
    if x = j.a ∧ y = j.b then 1 else if x = j.a ∨ y = j.b then 2 else 3

def table : Table V where
  d x y := if x ∈ A then (if y ∈ A then j.f.d x y else j.cross x y)
    else (if y ∈ A then j.cross y x else j.g.d x y)
  tag x y := if x ∈ A then (if y ∈ A then j.f.tag x y else j.badge x y)
    else (if y ∈ A then j.badge y x else j.g.tag x y)

theorem dl {x y} (hx : x ∈ A) (hy : y ∈ A) : j.table.d x y = j.f.d x y := by
  simp [table,hx,hy]
theorem dr {x y} (hx : x ∈ B) (hy : y ∈ B) : j.table.d x y = j.g.d x y := by
  simp [table,j.out hx,j.out hy]
theorem dc {x y} (hx : x ∈ A) (hy : y ∈ B) : j.table.d x y = j.cross x y := by
  simp [table,hx,j.out hy]
theorem db {x y} (hx : x ∈ A) (hy : y ∈ B) : j.table.d y x = j.cross x y := by
  simp [table,hx,j.out hy]
theorem tl {x y} (hx : x ∈ A) (hy : y ∈ A) : j.table.tag x y = j.f.tag x y := by
  simp [table,hx,hy]
theorem tr {x y} (hx : x ∈ B) (hy : y ∈ B) : j.table.tag x y = j.g.tag x y := by
  simp [table,j.out hx,j.out hy]
theorem tc {x y} (hx : x ∈ A) (hy : y ∈ B) : j.table.tag x y = j.badge x y := by
  simp [table,hx,j.out hy]
theorem tb {x y} (hx : x ∈ A) (hy : y ∈ B) : j.table.tag y x = j.badge x y := by
  simp [table,hx,j.out hy]

theorem cheap : j.table.d j.a j.b = L := by
  rw [j.dc j.ha.mem j.hb.mem]
  simp [cross, j.left.zero j.ha.mem, j.right.zero j.hb.mem]

theorem tipL {y} (hy : y ∈ B) : j.cross j.u y = 2 * L := by
  unfold cross
  rw [j.ha.far, max_eq_left (j.right.diam hy j.hb.mem), two_mul]
theorem tipR {x} (hx : x ∈ A) : j.cross x j.v = 2 * L := by
  unfold cross
  rw [j.hb.far, max_eq_right (j.left.diam hx j.ha.mem), two_mul]

theorem bound {x y} (hx : x ∈ A) (hy : y ∈ B) : j.cross x y ≤ 2 * L := by
  rw [two_mul]
  exact Nat.add_le_add_left (max_le (j.left.diam hx j.ha.mem) (j.right.diam hy j.hb.mem)) _

theorem valid : Antipodal j.table (A ∪ B) (2 * L) where
  zero := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact (j.dl h h).trans (j.left.zero h)
    · exact (j.dr h h).trans (j.right.zero h)
  sym := by
    intro x y hx hy
    rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hy with k|k
    · rw [j.dl h k,j.dl k h,j.left.sym h k]
    · rw [j.dc h k,j.db h k]
    · rw [j.db k h,j.dc k h]
    · rw [j.dr h k,j.dr k h,j.right.sym h k]
  tags := by
    intro x y hx hy
    rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hy with k|k
    · rw [j.tl h k,j.tl k h,j.left.tags h k]
    · rw [j.tc h k,j.tb h k]
    · rw [j.tb k h,j.tc k h]
    · rw [j.tr h k,j.tr k h,j.right.tags h k]
  tri := by
    intro x y z hx hy hz
    rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hy with k|k <;>
      rcases Finset.mem_union.mp hz with l|l
    · rw [j.dl h l,j.dl h k,j.dl k l]; exact j.left.tri h k l
    · rw [j.dc h l,j.dl h k,j.dc k l]
      have := j.left.tri h k j.ha.mem
      unfold cross; omega
    · rw [j.dl h l,j.dc h k,j.db l k]
      have := j.left.diam h l
      unfold cross; omega
    · rw [j.dc h l,j.dc h k,j.dr k l,j.right.sym k l]
      have := j.right.tri l k j.hb.mem
      unfold cross; omega
    · rw [j.db l h,j.db k h,j.dl k l,j.left.sym k l]
      have := j.left.tri l k j.ha.mem
      unfold cross; omega
    · rw [j.dr h l,j.db k h,j.dc k l]
      have := j.right.diam h l
      unfold cross; omega
    · rw [j.db l h,j.dr h k,j.db l k]
      have := j.right.tri h k j.hb.mem
      unfold cross; omega
    · rw [j.dr h l,j.dr h k,j.dr k l]; exact j.right.tri h k l
  diam := by
    intro x y hx hy
    rcases Finset.mem_union.mp hx with h|h <;> rcases Finset.mem_union.mp hy with k|k
    · rw [j.dl h k]; have := j.left.diam h k; omega
    · rw [j.dc h k]; exact j.bound h k
    · rw [j.db k h]; exact j.bound k h
    · rw [j.dr h k]; have := j.right.diam h k; omega
  far := by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact ⟨j.v, Finset.mem_union_right _ j.hv, (j.dc h j.hv).trans (j.tipR h)⟩
    · exact ⟨j.u, Finset.mem_union_left _ j.hu, (j.db j.hu h).trans (j.tipL h)⟩

end Join
end OrdinalMST.Priority
end
