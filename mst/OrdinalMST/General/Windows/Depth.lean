import OrdinalMST.General.Windows.EnvelopeRows
import OrdinalMST.General.Windows.CommonMesh

/-!
# The finite integral of the empty-window depth

Split each window by the first interval strictly to the right of its
left endpoint. Integrating these strips on any mesh resolving the
occurrence and clipping coordinates gives the exact arm area.
-/

noncomputable section
namespace OrdinalMST.Window

open OrdinalMST.Balance

private def part (p t x : ℝ) : ℝ := if x < p then 0 else max (t-x) 0

private theorem part_sum {a b p t : ℝ} (q : Mesh a b) (hp : q.Cut p) (ht : q.Cut t) :
    q.eval (part p t) = strip (max p a) (max p b) t := by
  induction q with
  | @segment a b hab =>
    simp only [Mesh.eval, part]
    rcases hp with h | h
    · rw [if_neg (by linarith : ¬ (a+b)/2 < p), max_eq_right h, max_eq_right (h.trans hab)]
      unfold strip
      have hh := Mesh.hinge (Mesh.segment hab) ht
      rw [Mesh.eval] at hh
      linarith only [hh]
    · rw [max_eq_left (hab.trans h), max_eq_left h]
      unfold strip
      rw [sub_self]
      rcases eq_or_lt_of_le hab with he | he
      · rw [he, sub_self, zero_mul]
      · rw [if_pos (by linarith : (a+b)/2 < p), mul_zero]
  | split _ _ ih jh =>
    rw [Mesh.eval, ih hp.1 ht.1, jh hp.2 ht.2]
    unfold strip
    ring

private theorem part_full {o p t : ℝ} (q : Mesh o 1) (hp : q.Cut p) (ht : q.Cut t)
    (hpo : o ≤ p) (ht1 : t ≤ 1) :
    q.eval (part p t) = max (t-p) 0 ^ 2/2 := by
  rw [part_sum q hp ht, max_eq_left hpo]
  unfold strip
  rw [max_eq_right (sub_nonpos.mpr (ht1.trans (le_max_right p 1)))]
  ring

namespace Arm

variable {V : Type*} [PseudoMetricSpace V] {a : Arm V} {i : ℕ} {x : ℝ}

/-- On a single strip the next right endpoint, clipped at 1/2,
determines the depth, even when the whole strip follows the cutoff. -/
theorem depth_strip (hi : i ≤ a.n) (hx : x < a.l i)
    (prev : ∀ j < i, a.l j ≤ x) :
    a.depth x = max (min (a.r i) (1/2) - x) 0 := by
  by_cases he : (a.ahead x).Nonempty
  · obtain ⟨j, hj, hxj, hd, hjmin⟩ := first_right he
    have hij : i ≤ j := le_of_not_gt (fun h => (not_le.mpr hxj) (prev _ h))
    have hir := (a.ord.right i j hij hj.1).trans_lt hj.2
    have heq := le_antisymm (hjmin i ⟨hi, hir⟩ hx) hij
    rw [heq] at hd
    rw [hd, min_eq_left hir.le, max_eq_left (sub_nonneg.mpr (hx.le.trans (a.ord.valid i hi)))]
  · have hr : 1/2 ≤ a.r i := le_of_not_gt fun h =>
      he ⟨i, ahead_iff.mpr ⟨⟨hi, h⟩, hx⟩⟩
    rw [depth, dif_neg he, min_eq_right hr]

private theorem depth_last (a : Arm V) (hx : a.l a.n ≤ x) :
    a.depth x = max (1/2-x) 0 := by
  have hempty : ¬ (a.ahead x).Nonempty := by
    rintro ⟨i, hi⟩
    obtain ⟨hk, hl⟩ := ahead_iff.mp hi
    exact (not_le.mpr hl) ((a.ord.left i a.n hk.1 le_rfl).trans hx)
  rw [depth, dif_neg hempty]

/-- This list of breaks is sufficient for exact integration of the depth. -/
structure DepthCuts (a : Arm V) (q : Mesh a.o 1) : Prop where
  left : ∀ i ≤ a.n, q.Cut (a.l i)
  right : ∀ i ≤ a.n, q.Cut (a.r i)
  half : q.Cut (1/2)

theorem depth_integral (q : Mesh a.o 1) (cuts : DepthCuts a q) :
    q.eval a.depth = a.toFace.armArea (a.l 0-a.o) (1/2) := by
  let d := fun i => min (a.r i) (1/2)
  let truncatedDepth := fun i x => if x < a.l i then a.depth x else 0
  have cut (i : ℕ) (hi : i ≤ a.n) : q.Cut (d i) := by
    unfold d
    rcases le_total (a.r i) (1/2) with h | h
    · rw [min_eq_left h]; exact cuts.right i hi
    · rw [min_eq_right h]; exact cuts.half
  have left (i : ℕ) (hi : i ≤ a.n) : a.o ≤ a.l i :=
    a.start.trans (a.ord.left 0 i (Nat.zero_le _) hi)
  have hp (k : ℕ) (hk : k ≤ a.n) :
      q.eval (truncatedDepth k) = strip a.o (a.l 0) (d 0) + area a.l d k := by
    induction k with
    | zero =>
      have hfun : truncatedDepth 0 = fun x => max (d 0-x) 0 - part (a.l 0) (d 0) x := by
        funext x
        dsimp [truncatedDepth, part]
        by_cases h : x < a.l 0
        · rw [if_pos h, if_pos h, sub_zero]
          exact depth_strip (Nat.zero_le _) h (by intro j hj; omega)
        · rw [if_neg h, if_neg h, sub_self]
      rw [hfun, q.sub, q.hinge (cut _ hk), part_full q (cuts.left _ hk) (cut _ hk) a.start
          ((min_le_right _ _).trans (by norm_num)),
        max_eq_right (show d 0-1 ≤ 0 by linarith only [show d 0 ≤ 1/2 from min_le_right _ _])]
      simp only [strip, area, Finset.range_zero, Finset.sum_empty]
      ring
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have hfun : truncatedDepth (k+1) = fun x =>
          truncatedDepth k x + (part (a.l k) (d (k+1)) x - part (a.l (k+1)) (d (k+1)) x) := by
        funext x
        simp only [truncatedDepth, part]
        by_cases h : x < a.l k
        · have h' := h.trans_le (a.ord.left k (k+1) (Nat.le_succ _) hk)
          rw [if_pos h, if_pos h, if_pos h', if_pos h']
          ring
        rw [if_neg h, if_neg h]
        by_cases h' : x < a.l (k+1)
        · rw [if_pos h', if_pos h', zero_add, sub_zero]
          exact depth_strip hk h' (fun i hi =>
            (a.ord.left i k (Nat.le_of_lt_succ hi) hk').trans (le_of_not_gt h))
        · rw [if_neg h', if_neg h']
          ring
      have hd : d (k+1) ≤ 1 := (min_le_right _ _).trans (by norm_num)
      rw [hfun, q.add, q.sub, ih hk',
        part_full q (cuts.left _ hk') (cut _ hk) (left _ hk') hd,
        part_full q (cuts.left _ hk) (cut _ hk) (left _ hk) hd]
      unfold area
      rw [Finset.sum_range_succ, ← add_assoc]
      rfl
  have tail : a.depth = fun x => truncatedDepth a.n x + part (a.l a.n) (1/2) x := by
    funext x
    simp only [truncatedDepth, part]
    by_cases h : x < a.l a.n
    · rw [if_pos h, if_pos h, add_zero]
    · rw [if_neg h, if_neg h, zero_add]
      exact a.depth_last (le_of_not_gt h)
  have hb : a.toFace.before (1/2) = area a.l d a.n := by
    unfold Face.before area
    apply Finset.sum_congr rfl
    intro i hi
    have hle : a.r (i+1) ≤ a.l a.n := by
      rw [← a.ord.last]
      exact a.ord.right (i+1) _ (Finset.mem_range.mp hi) le_rfl
    simp only [d, ← min_assoc, min_eq_left hle]
  rw [tail, q.add, hp _ le_rfl, part_full q (cuts.left _ le_rfl) cuts.half
      (left _ le_rfl) (by norm_num)]
  unfold Face.armArea
  rw [hb, sub_sub_cancel]
  dsimp [d]
  rw [a.ord.first]

end Arm
end OrdinalMST.Window
end
