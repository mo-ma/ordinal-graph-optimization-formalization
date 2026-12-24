import OrdinalMST.General.Potential.Potential
import OrdinalMST.Core.Model
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Telescoping along a sequence of Kruskal merges

The trace carries the oriented accepted edges in scan order. Its two
numerical indices record the actual total shortening and the sum of the
chord lengths credited at retirement. No potential or cost inequalities
are part of the trace. Each nonroot side of a merge must supply local
witnesses P for its live runs. The application instantiates P using a
representative occurrence, its shortening history, and window estimates.
-/

namespace OrdinalMST

noncomputable section

structure Block where
  rooted : Bool
  live : List Run

abbrev Forest := List Block

def potential (cs : Forest) := (cs.map fun c => pot c.rooted c.live).sum
def runEnds (us : List Run) := (us.map fun u => u.L + u.R).sum
def runAttach (us : List Run) := (us.map Run.H).sum
def initialEnds (cs : Forest) := (cs.map fun c => runEnds c.live).sum
def initialAttach (cs : Forest) := (cs.map fun c => runAttach c.live).sum
def Fresh (cs : Forest) := ∀ c ∈ cs, ∀ u ∈ c.live, u.E = 0

@[simp] theorem potential_cons (r : Bool) (xs : List Run) (cs : Forest) :
    potential (⟨r, xs⟩ :: cs) = pot r xs + potential cs := by
  simp [potential]

theorem potential_nonneg (cs : Forest) : 0 ≤ potential cs := by
  induction cs with
  | nil => simp [potential]
  | cons c cs ih =>
    rcases c with ⟨r, xs⟩
    rw [potential_cons]
    exact add_nonneg (pot_nonneg r xs) ih

private theorem initial_runs (xs : List Run) (h : ∀ u ∈ xs, u.E = 0) :
    reserves xs + peak xs ≤ endCoeff * runEnds xs +
      heightCoeff * attachCoeff * runAttach xs := by
  induction xs with
  | nil => simp [reserves, peak, runEnds, runAttach]
  | cons x xs ih =>
    have h₁ := x.initial (h x List.mem_cons_self)
    have h₂ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have h₃ : max x.h (peak xs) ≤ x.h + peak xs :=
      max_le (le_add_of_nonneg_right (peak_nonneg _)) (le_add_of_nonneg_left x.ht.nonneg)
    simp only [reserves, peak, runEnds, runAttach, List.map_cons, List.sum_cons] at *
    linarith only [h₁, h₂, h₃]

theorem potential_initial {cs : Forest} (fresh : Fresh cs) :
    potential cs ≤ endCoeff * initialEnds cs +
      heightCoeff * attachCoeff * initialAttach cs := by
  induction cs with
  | nil => simp [potential, initialEnds, initialAttach]
  | cons c cs ih =>
    rcases c with ⟨r, xs⟩
    have h₁ := initial_runs xs (fresh _ List.mem_cons_self)
    have h₂ := ih (fun c hc => fresh _ (List.mem_cons_of_mem _ hc))
    rw [potential_cons]
    simp only [initialEnds, initialAttach, List.map_cons, List.sum_cons] at h₂ ⊢
    cases r <;> simp only [pot, Bool.false_eq_true, if_false, if_true] <;>
      linarith only [h₁, h₂, peak_nonneg xs]

variable {V : Type*} [PseudoMetricSpace V]

/-- A compositional trace. A permutation may bring a chosen component or
chosen run to the front. The join rule does not need adjacency for its
cost bound, so the trace also permits a larger class of joins. -/
inductive Trace (rank : V → V → ℕ) (P : V → V → List Run → Prop) :
    Forest → Forest → List (V × V) → ℝ → ℝ → Prop where
  | perm {cs ds : Forest} (h : cs.Perm ds) : Trace rank P cs ds [] 0 0
  | runs {r : Bool} {xs ys : List Run} {cs : Forest} (h : xs.Perm ys) :
      Trace rank P (⟨r,xs⟩ :: cs) (⟨r,ys⟩ :: cs) [] 0 0
  | shorten {r : Bool} {u v : Run} {xs : List Run} {cs : Forest} {δ : ℝ}
      (hs : u.Shortens v δ) :
      Trace rank P (⟨r,u :: xs⟩ :: cs) (⟨r,v :: xs⟩ :: cs) [] δ 0
  | join {r : Bool} {u v z : Run} {xs : List Run} {cs : Forest}
      (hj : u.Joins v z) :
      Trace rank P (⟨r,u :: v :: xs⟩ :: cs) (⟨r,z :: xs⟩ :: cs) [] 0 0
  | retire {r : Bool} {u : Run} {xs : List Run} {cs : Forest} {b : ℝ}
      (hb : b ≤ 2 * u.R) :
      Trace rank P (⟨r,u :: xs⟩ :: cs) (⟨r,xs⟩ :: cs) [] 0 b
  | merge {r s : Bool} {xs ys : List Run} {cs : Forest} {x y : V}
      (acc : Accepted rank x y) (one : ¬ (r = true ∧ s = true))
      (left : r = false → P x y xs)
      (right : s = false → P y x ys) :
      Trace rank P (⟨r,xs⟩ :: ⟨s,ys⟩ :: cs) (⟨r || s, xs ++ ys⟩ :: cs) [(x,y)] 0 0
  | seq {cs ds fs : Forest} {es et : List (V × V)} {d e b c : ℝ}
      (first : Trace rank P cs ds es d b) (second : Trace rank P ds fs et e c) :
      Trace rank P cs fs (es ++ et) (d+e) (b+c)

variable {rank : V → V → ℕ} {P : V → V → List Run → Prop}
  {cs ds : Forest} {es : List (V × V)} {d b : ℝ}

theorem Trace.telescope (trace : Trace rank P cs ds es d b) (legal : LegalOrder rank)
    (price : ∀ {x y us}, Accepted rank x y → P x y us → dist x y ≤ peak us) :
    potential ds + edgeCost es + (endCoeff-1)*b ≤
      potential cs + heightCoeff * stretchCoeff * d := by
  induction trace with
  | perm h =>
    have hp := (h.map (fun c => pot c.rooted c.live)).sum_eq
    simp only [potential, hp, edgeCost, List.map_nil, List.sum_nil, mul_zero, add_zero, le_refl]
  | @runs r _ _ _ h =>
    simp [edgeCost, pot_perm r h]
  | @shorten r u v xs cs δ hs =>
    simp only [potential_cons, edgeCost, List.map_nil, List.sum_nil]
    linarith only [pot_shorten r xs hs]
  | @join r u v z xs cs hj =>
    simp only [potential_cons, edgeCost, List.map_nil, List.sum_nil]
    linarith only [pot_join r xs hj]
  | @retire r u xs cs b hb =>
    simp only [potential_cons, edgeCost, List.map_nil, List.sum_nil]
    linarith only [pot_retire r u xs hb]
  | @merge r s xs ys cs x y acc one left right =>
    have hl : r = false → dist x y ≤ peak xs := by
      intro hr
      exact price acc (left hr)
    have hr : s = false → dist x y ≤ peak ys := by
      intro hs
      rw [dist_comm]
      exact price (acc.symm legal) (right hs)
    simp only [potential_cons, edgeCost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    linarith only [pot_merge one hl hr]
  | seq _ _ ih₁ ih₂ =>
    simp only [edgeCost, List.map_append, List.sum_append] at ih₁ ih₂ ⊢
    linarith only [ih₁, ih₂]

theorem Trace.cost_le_budget (trace : Trace rank P cs ds es d b) (legal : LegalOrder rank)
    (fresh : Fresh cs)
    (price : ∀ {x y us}, Accepted rank x y → P x y us → dist x y ≤ peak us) :
    edgeCost es ≤ budget (initialEnds cs) (initialAttach cs) d b := by
  unfold budget
  linarith only [trace.telescope legal price, potential_initial fresh, potential_nonneg ds]

end

end OrdinalMST
