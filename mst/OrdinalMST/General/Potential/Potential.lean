import OrdinalMST.General.Potential.Accounting
import OrdinalMST.General.Potential.JoinHeight

/-!
# Potential of a forest of live runs

This module works with the actual height equations and numerical updates.
There are no hypotheses on the change of the potential. The list order
of runs within a component is immaterial.
-/

namespace OrdinalMST

noncomputable section

structure Run where
  L : ℝ
  R : ℝ
  H : ℝ
  E : ℝ
  h : ℝ
  left : 0 ≤ L
  right : 0 ≤ R
  attach : 0 ≤ H
  energy : 0 ≤ E
  ht : IsHeight L R (E + (118/100)^2 * H^2) h

namespace Run

def reserve (u : Run) := runF u.h u.L u.R - u.h

/-- The virtual bottom end D/2 pays for its chain at retirement. -/
theorem credit (u : Run) : (endCoeff - 1) * (2 * u.R) ≤ u.reserve := by
  unfold reserve endCoeff runF
  rcases le_total u.L u.R with h | h
  · linarith only [h, min_le_left u.L (u.h/2),
      min_le_left u.R (u.h/2), min_le_right u.R (u.h/2)]
  · linarith only [h, min_le_left u.L (u.h/2),
      min_le_left u.R (u.h/2), min_le_right u.L (u.h/2)]

theorem reserve_nonneg (u : Run) : 0 ≤ u.reserve := by
  have hc := u.credit
  unfold endCoeff at hc
  linarith only [hc, u.right]

theorem initial (u : Run) (he : u.E = 0) :
    u.reserve + u.h ≤ endCoeff * (u.L + u.R) + heightCoeff * attachCoeff * u.H := by
  have ht := u.ht
  rw [he, zero_add] at ht
  have hy := (ht.singleton u.left u.right u.attach).2
  unfold Y at hy
  unfold reserve runF endCoeff heightCoeff attachCoeff
  linarith only [hy]

/-- Rules for editing live runs. These conditions refer only to
end weights, energy, attachment, and the height update. -/
structure Shortens (u v : Run) (δ : ℝ) : Prop where
  size : 0 ≤ δ
  left : v.L = u.L
  right : v.R = u.R
  attachment : v.H = u.H
  update : Y u.L u.R v.h = Y u.L u.R u.h + 1426 / 1000 * δ

structure Joins (u v z : Run) : Prop where
  shared : v.L = u.R
  left : z.L = u.L
  right : z.R = v.R
  energy : z.E = u.E + v.E + 2 * u.R^2
  attachment : z.H = max u.H v.H

theorem Joins.gain {u v z : Run} (hj : Joins u v z) :
    u.h ≤ z.h ∧ v.h ≤ z.h ∧
      z.reserve + z.h + min u.h v.h ≤ u.reserve + u.h + (v.reserve + v.h) := by
  have hv := v.ht
  have hz := z.ht
  rw [hj.shared] at hv
  rw [hj.left, hj.right, hj.energy, hj.attachment] at hz
  obtain ⟨hu, hv', hc⟩ := sharp_concat_height u.right u.attach v.attach
    u.energy v.energy u.ht hv hz
  refine ⟨hu, hv', ?_⟩
  unfold reserve
  rw [hj.left, hj.right, hj.shared]
  linarith only [hc]

theorem Shortens.gain {u v : Run} {δ : ℝ} (hs : Shortens u v δ) :
    u.h ≤ v.h ∧
      v.reserve + v.h = u.reserve + u.h + heightCoeff * stretchCoeff * δ := by
  have hy := hs.update
  constructor
  · by_contra! h
    have ht := v.ht
    rw [hs.left, hs.right] at ht
    have hi := Y_strict ht.branch h
    linarith only [hi, hy, hs.size]
  · unfold Y at hy
    unfold reserve runF heightCoeff stretchCoeff
    rw [hs.left, hs.right]
    linarith only [hy]

end Run

def peak : List Run → ℝ
  | [] => 0
  | u :: us => max u.h (peak us)

def reserves : List Run → ℝ
  | [] => 0
  | u :: us => u.reserve + reserves us

theorem peak_append (xs ys : List Run) : peak (xs ++ ys) = max (peak xs) (peak ys) := by
  induction xs with
  | nil =>
    have : 0 ≤ peak ys := by
      cases ys with
      | nil => exact le_rfl
      | cons y ys => exact y.ht.nonneg.trans (le_max_left _ _)
    simp [peak, max_eq_right this]
  | cons x xs ih => simp only [List.cons_append, peak, ih, max_assoc]

theorem reserves_append (xs ys : List Run) :
    reserves (xs ++ ys) = reserves xs + reserves ys := by
  induction xs <;> simp_all [reserves, add_assoc]

theorem peak_member {u : Run} {xs : List Run} (hu : u ∈ xs) : u.h ≤ peak xs := by
  induction xs with
  | nil => cases hu
  | cons x xs ih =>
    rcases List.mem_cons.mp hu with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem peak_nonneg (xs : List Run) : 0 ≤ peak xs := by
  cases xs with
  | nil => exact le_rfl
  | cons x xs => exact x.ht.nonneg.trans (le_max_left _ _)

def pot (root : Bool) (xs : List Run) : ℝ :=
  reserves xs + if root then 0 else peak xs

theorem pot_perm {xs ys : List Run} (r : Bool) (h : xs.Perm ys) :
    pot r xs = pot r ys := by
  have hp : reserves xs = reserves ys ∧ peak xs = peak ys := by
    induction h with
    | nil => exact ⟨rfl, rfl⟩
    | cons x _ ih => simp [peak, reserves, ih.1, ih.2]
    | swap x y xs => simp only [peak, reserves, add_left_comm, max_left_comm, and_self]
    | trans _ _ ih ij => exact ⟨ih.1.trans ij.1, ih.2.trans ij.2⟩
  simp only [pot, hp.1, hp.2]

theorem pot_nonneg (r : Bool) (xs : List Run) : 0 ≤ pot r xs := by
  have aux : 0 ≤ reserves xs := by
    induction xs with
    | nil => exact le_rfl
    | cons x xs ih => exact add_nonneg x.reserve_nonneg ih
  cases r <;> simp [pot, aux, add_nonneg aux (peak_nonneg xs)]

/-- Only the component containing the root is exempt from a price certificate. -/
theorem pot_merge {xs ys : List Run} {r s : Bool} {g : ℝ}
    (one : ¬ (r = true ∧ s = true))
    (hx : r = false → g ≤ peak xs) (hy : s = false → g ≤ peak ys) :
    pot (r || s) (xs ++ ys) + g ≤ pot r xs + pot s ys := by
  unfold pot
  rw [reserves_append, peak_append]
  cases r <;> cases s <;> simp_all
  · rcases le_total (peak xs) (peak ys) with h | h
    · rw [max_eq_right h]
      linarith
    · rw [max_eq_left h]
      linarith
  · linarith
  · linarith

theorem pot_retire (r : Bool) (u : Run) (xs : List Run) {b : ℝ} (hb : b ≤ 2 * u.R) :
    pot r xs + (endCoeff - 1) * b ≤ pot r (u :: xs) := by
  have he := u.credit
  unfold endCoeff at *
  cases r <;> simp only [pot, reserves, peak, Bool.false_eq_true, if_false, if_true] <;>
    linarith only [he, hb, le_max_right u.h (peak xs)]

theorem pot_shorten (r : Bool) (xs : List Run) {u v : Run} {δ : ℝ} (hs : u.Shortens v δ) :
    pot r (v :: xs) ≤ pot r (u :: xs) + heightCoeff * stretchCoeff * δ := by
  obtain ⟨hle, hcost⟩ := hs.gain
  cases r <;> simp only [pot, reserves, peak, Bool.false_eq_true, if_false, if_true]
  · rcases le_total v.h (peak xs) with h | h
    · rw [max_eq_right h]
      linarith only [hle, hcost, le_max_right u.h (peak xs)]
    · rw [max_eq_left h]
      linarith only [hcost, le_max_left u.h (peak xs)]
  · linarith only [hle, hcost]

theorem pot_join (r : Bool) (xs : List Run) {u v z : Run} (hj : u.Joins v z) :
    pot r (z :: xs) ≤ pot r (u :: v :: xs) := by
  obtain ⟨hu, hv, hc⟩ := hj.gain
  have hs : z.reserve + z.h ≤ u.reserve + v.reserve + max u.h v.h := by
    linarith only [hc, min_add_max u.h v.h]
  have hle := max_le hu hv
  cases r <;> simp only [pot, reserves, peak, Bool.false_eq_true, if_false, if_true]
  · rw [← max_assoc]
    rcases le_total z.h (peak xs) with h | h
    · rw [max_eq_right h]
      linarith only [hs, hle, le_max_right (max u.h v.h) (peak xs)]
    · rw [max_eq_left h]
      linarith only [hs, le_max_left (max u.h v.h) (peak xs)]
  · linarith only [hs, hle]

end

end OrdinalMST
