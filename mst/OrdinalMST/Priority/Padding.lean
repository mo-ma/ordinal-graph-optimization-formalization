import OrdinalMST.Priority.Accounting
import OrdinalMST.Priority.Table
import Mathlib.Tactic.Positivity

/-! # Padding a block to an arbitrary larger set

All outside points are coincident before perturbation. The tie tag on
an exit is larger than every internal tag. As a result the original
block is closed in every realization of the padded table.
-/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical
variable {V : Type*} [Fintype V] {A : Finset V} {g : Table V} {L : ℕ}

private def topTag (g : Table V) := Finset.univ.sup (fun e : V × V => g.tag e.1 e.2) + 1

def pad (g : Table V) (A : Finset V) (L : ℕ) : Table V where
  d x y := if x ∈ A then (if y ∈ A then g.d x y else L) else (if y ∈ A then L else 0)
  tag x y := if x ∈ A ∧ y ∈ A then g.tag x y else topTag g

theorem On.pad (hg : On g A L) : On (pad g A L) Finset.univ L where
  zero := by
    intro x _
    by_cases h : x ∈ A
    · simp [Priority.pad,h,hg.zero h]
    · simp [Priority.pad,h]
  sym := by
    intro x y _ _
    by_cases h : x ∈ A <;> by_cases k : y ∈ A <;> simp [Priority.pad,h,k]
    exact hg.sym h k
  tags := by
    intro x y _ _
    by_cases h : x ∈ A <;> by_cases k : y ∈ A <;> simp [Priority.pad,h,k]
    exact hg.tags h k
  tri := by
    intro x y z _ _ _
    by_cases h : x ∈ A <;> by_cases k : y ∈ A <;> by_cases l : z ∈ A <;>
      simp [Priority.pad,h,k,l]
    · exact hg.tri h k l
    · exact (hg.diam h l).trans (Nat.le_add_right _ _)
  diam := by
    intro x y _ _
    by_cases h : x ∈ A <;> by_cases k : y ∈ A <;> simp [Priority.pad,h,k]
    exact hg.diam h k

variable [PseudoMetricSpace V] {p : V → V → ℕ} {δ : ℝ}

theorem unpad (hg : On g A L) (r : Realizes (pad g A L) p Finset.univ δ) :
    Realizes g p A δ ∧ Closed A := by
  refine ⟨r.restrict (Finset.subset_univ _)
    (fun {_ _} hx hy => by simp [pad,hx,hy]) (fun {_ _} hx hy => by simp [pad,hx,hy]),?_⟩
  intro x y z hx hy hz ne
  have nz : x ≠ z := fun h => hz (h ▸ hx)
  refine r.row (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) ne nz (key_lt ?_)
  have ht : g.tag x y < topTag g := Nat.lt_succ_of_le (Finset.le_sup
    (f := fun e : V × V => g.tag e.1 e.2) (Finset.mem_univ (x,y)))
  simp only [pad,hx,hy,hz,if_true,if_false,and_self,and_false,ht,and_true]
  exact lt_or_eq_of_le (hg.diam hx hy)

theorem pad_budget {M : ℝ} (hne : A.Nonempty) (hδ : 0 < δ)
    (r : Realizes (pad g A L) p Finset.univ δ) (hb : Budget A M) :
    Budget (Finset.univ : Finset V) (M + L + (Fintype.card V + 1 : ℝ) * δ) := by
  let B := Finset.univ \ A
  have all : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ A)
  by_cases h : B.Nonempty
  · obtain ⟨b,hb'⟩ := h
    obtain ⟨a,ha⟩ := hne
    have notA {x} (hx : x ∈ B) : x ∉ A := (Finset.mem_sdiff.mp hx).2
    have extra : Budget B ((Fintype.card V : ℝ) * δ) := by
      let T := B.image fun x => (b,x)
      have path {x} (hx : x ∈ B) : EdgesReach T.toList b x :=
        step (e := (b,x)) (Finset.mem_toList.mpr (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
      refine ⟨T,fun i hi j hj => (back (path hi)).trans (path hj),?_⟩
      have cost (e) (he : e ∈ T) : w e ≤ δ := by
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
        simpa [w,pad,notA hb',notA hx] using r.high (Finset.mem_univ b) (Finset.mem_univ x)
      have count : T.card ≤ Fintype.card V := Finset.card_image_le.trans (Finset.card_le_univ _)
      exact (T.sum_le_card_nsmul w δ cost).trans (by
        rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) hδ.le)
    have connection : dist a b ≤ L + δ := by
      simpa [pad,ha,notA hb'] using r.high (Finset.mem_univ a) (Finset.mem_univ b)
    have j := hb.join extra ha hb'
    rw [all] at j
    exact j.mono (by linarith only [connection])
  · have eq : A = Finset.univ := by
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.union_empty] at all
      exact all
    rw [eq] at hb
    exact hb.mono (by
      exact le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
        (le_add_of_nonneg_right (by positivity)))

end OrdinalMST.Priority
end
