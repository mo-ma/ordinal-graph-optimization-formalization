import OrdinalMST.General.Windows.EnvelopeRows
import OrdinalMST.General.Windows.Normalize

/-!
# Constructing the row profiles from meshes on the actual arm

For each pass the only free data are the partitions, breakpoints, and
comparisons of their sums. The slice functions, labels and boundary
values in the profiles are determined by the input arm. The tail is
extended by zero beyond the leftmost site.
-/

noncomputable section
namespace OrdinalMST.Window

open Balance

variable {V : Type*} [PseudoMetricSpace V]

namespace Arm

def normalizedArea (a : Arm V) : ℝ :=
  a.toFace.armArea (a.l 0 - a.o) (1/2)

/-- The site determining U is the first surviving positive interval. -/
structure First (a : Arm V) (U : ℝ) where
  i : ℕ
  keep : a.Keep i
  pos : 0 < a.l i
  first : ∀ j < i, a.l j ≤ 0
  scale : U = 1 - 2*a.r i

structure PositiveMesh (z : ℝ) where
  l : Mesh 0 (1-z)
  m : Mesh (1-z) (1/2)
  r : Mesh (1/2) 1
  cut : r.Cut z

variable {a : Arm V} {z U : ℝ}

/-- All five positive-row requirements follow from the arm. -/
def PositiveMesh.profile (q : PositiveMesh z) (w : First a U)
    (hz : z ≤ 713/1000) : Positive z U where
  l := q.l
  m := q.m
  r := q.r
  cut := q.cut
  g := a.vert z U
  D := a.depth
  nonneg := fun x _ _ => a.depth_nonneg x
  envelope := fun _ hx hx' => a.positive_row U hz hx (by linarith only [hx'])
  firstSite := by
    intro x hx _
    refine positive_floor w.keep w.scale ?_ hx
    intro j _ hj
    exact le_of_not_gt (fun h => (not_le_of_gt hj) (w.first j h))
  above := fun _ h _ => a.depth_zero h.le
  vertical := fun _ _ h => a.vert_ge z U h.le

structure FrontMesh (z M : ℝ) where
  q : Mesh 0 (2*z-1)
  cut₁ : q.Cut (2*(M-1/2)/3)
  cut₂ : q.Cut (M-z)

/-- The clipped envelope at zero gives the vertical estimate. -/
def FrontMesh.profile (q : FrontMesh z (min (a.boundary z U) (3*z-1)))
    (hz : z ≤ 713/1000) : Front z (min (a.boundary z U) (3*z-1)) where
  q := q.q
  cut₁ := q.cut₁
  cut₂ := q.cut₂
  P := a.P z U
  Q := a.Q z U
  E := a.negativeExcess z U
  vertical := by
    intro t ht _
    have h : a.env z U (-t) ≤ -a.boundary z U := by
      rw [boundary, neg_neg]
      exact threshold_mono le_rfl (fun _ hx => hx.le.trans (by linarith only [ht]))
    unfold P vert
    refine le_min ((min_le_right _ _).trans ?_) (min_le_left _ _)
    linarith only [h, min_le_left (a.boundary z U) (3*z-1)]
  basic := fun t ht _ => a.row_excess U hz (by linarith only [ht] : -t ≤ 1)

/-- Required finite-sum comparisons at one cutoff when a negative
range is needed. The loss is measured in the coordinate v = U - t. -/
structure NegativeMesh (a : Arm V) (hz : z ≤ 713/1000) (p : Positive z U) where
  grid : FrontMesh z (min (a.boundary z U) (3*z-1))
  q : Mesh 0 (U-(2*z-1))
  cut : q.Cut (U-z)
  lossExchange : p.L = q.eval (fun v => lost z (U-v) (a.horiz z U (-(U-v))))
  frontExchange : (grid.profile hz).crossing ≤ p.W
  budget : p.excess + (grid.profile hz).excess ≤ 2*a.normalizedArea

variable {p : Positive z U} {hz : z ≤ 713/1000}

def NegativeMesh.profile (n : NegativeMesh a hz p) :
    Negative z U (a.boundary z U) a.normalizedArea p where
  f := n.grid.profile hz
  q := n.q
  cut := n.cut
  h := fun t => a.horiz z U (-t)
  lossExchange := n.lossExchange
  frontExchange := n.frontExchange
  budget := n.budget

/-- The positive-only budget is needed only if the negative range is
empty. Otherwise it follows by dropping nonnegative front excess. -/
structure Pass (w : First a U) (hz : z ≤ 713/1000) where
  grid : PositiveMesh z
  small : U ≤ 2*z-1 → (grid.profile w hz).excess ≤ 2*a.normalizedArea
  neg : 2*z-1 < U → NegativeMesh a hz (grid.profile w hz)

variable {w : First a U}

def Pass.profile (s : Pass w hz) : Profile z U (a.boundary z U) a.normalizedArea where
  p := s.grid.profile w hz
  boundary := (boundary_bounds w.keep w.pos w.scale hz).1
  neg := fun h => (s.neg h).profile
  budget := by
    rcases le_or_gt U (2*z-1) with h | h
    · exact s.small h
    · let f := (s.neg h).profile.f
      have hf : 0 ≤ f.excess := f.q.nonneg (fun _ ht ht' =>
        (le_max_right _ _).trans (f.basic _ ht ht'))
      exact (le_add_of_nonneg_right hf).trans (s.neg h).profile.budget

/-- Extend a row function by zero beyond the domain of the arm. -/
def extend (a : Arm V) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ -a.o then f t else 0

theorem farBoundary_le (a : Arm V) (z U : ℝ) : a.farBoundary z U ≤ -a.o :=
  neg_le_neg (le_csSup (a.positions_bdd _ _ _) (Or.inl rfl))

theorem back_vertical (a : Arm V) (z U : ℝ) {t : ℝ} (ht : U < t) :
    min z (a.farBoundary z U-t) ≤ a.extend (a.P z U) t := by
  unfold extend
  split
  · have h : a.env z U (-t) ≤ -a.farBoundary z U := by
      rw [farBoundary, neg_neg]
      exact threshold_mono le_rfl (fun _ hx => hx.le.trans (neg_le_neg ht.le))
    unfold P vert
    exact le_min ((min_le_right _ _).trans (by linarith only [h])) (min_le_left _ _)
  · rename_i h
    exact (min_le_right _ _).trans (by linarith only [a.farBoundary_le z U, h])

theorem back_basic (a : Arm V) (U : ℝ) (hz : z ≤ 713/1000) {t : ℝ} (ht : 0 < t) :
    max (a.extend (a.P z U) t - a.extend (a.Q z U) t) 0 ≤
      a.extend (a.negativeExcess z U) t := by
  by_cases ho : t ≤ -a.o
  · simp only [extend, if_pos ho]
    exact a.row_excess U hz (by linarith only [ht] : -t ≤ 1)
  · simp [extend, ho]

/-- The remaining finite comparisons for the second pass. -/
structure TailMesh (n : NegativeMesh a hz p) where
  cuts : MiddleCuts n.q (a.boundary z U-U) (U+z-a.farBoundary z U)
  q : Mesh 0 (3*z-1-a.boundary z U)
  backCuts : BackCuts q (a.boundary z U-U) (U+z-a.farBoundary z U)
  backExchange : q.eval (fun x =>
    max (a.extend (a.Q z U) (a.boundary z U+x)-(1+(a.boundary z U+x))/3) 0) ≤ n.profile.f.W₂
  budget : p.excess + n.profile.f.excess +
    n.q.eval (fun v => a.negativeExcess z U (U-v)) +
    q.eval (fun x => a.extend (a.negativeExcess z U) (a.boundary z U+x)) ≤ 2*a.normalizedArea

/-- Obtain all middle and back row obligations for the second pass. -/
def TailMesh.profile {n : NegativeMesh a hz p} (tail : TailMesh n)
    (w : First a U) (hM : a.boundary (713/1000) U < (1+U)/2) :
    Further n.profile where
  N := a.farBoundary z U
  cuts := tail.cuts
  g := fun t => a.vert z U (-t)
  D := fun t => a.depth (-t)
  middle := fun _ ht ht' =>
    middle_row w.keep w.pos w.scale hM hz (by linarith only [ht, p.m.ordered]) ht'
  q := tail.q
  backCuts := tail.backCuts
  P := a.extend (a.P z U)
  Q := a.extend (a.Q z U)
  E := a.extend (a.negativeExcess z U)
  vertical := fun _ ht _ =>
    a.back_vertical z U ((boundary_bounds w.keep w.pos w.scale hz).1.trans_lt ht)
  basic := fun _ ht _ => by
    have hU : 0 < U := by linarith only [w.scale, w.keep.2]
    exact a.back_basic U hz (hU.trans ((boundary_bounds w.keep w.pos w.scale hz).1.trans_lt ht))
  backExchange := tail.backExchange
  budget := tail.budget

/-- Partitions and slice comparisons for the two prescribed cutoffs. -/
structure Meshes (w : First a U) where
  z : ℝ
  cutoff : z^2 = 1/2
  small : z ≤ 713/1000
  first : Pass w (show 713/1000 ≤ (713/1000 : ℝ) from le_rfl)
  second : Pass w small
  more : a.boundary (713/1000) U < (1+U)/2 → ∀ h : 2*z-1 < U,
    a.boundary z U < 3*z-1 → Nonempty (TailMesh (second.neg h))

def Meshes.profiles (m : Meshes w) : ArmProfiles U a.normalizedArea where
  z := m.z
  cutoff := m.cutoff
  M' := a.boundary (713/1000) U
  M := a.boundary m.z U
  first := m.first.profile
  second := m.second.profile
  bridge := by
    intro hM h hm
    obtain ⟨tail⟩ := m.more hM h hm
    exact ⟨tail.profile w hM⟩

end Arm

/-- Existence of partitions and exchanges for each normalized arm with
a first positive site. The functions integrated on all rows are fixed. -/
def HasArmMeshes (V : Type*) [PseudoMetricSpace V] : Prop :=
  ∀ (a : Arm V) (U : ℝ) (w : Arm.First a U), Nonempty (Arm.Meshes w)

theorem normalized_of_meshes (meshes : HasArmMeshes V) :
    ∀ (a : Arm V) (i : ℕ), a.Keep i → 0 < a.l i → (∀ j < i, a.l j ≤ 0) →
      Nonempty (ArmProfiles (1-2*a.r i) (a.toFace.armArea (a.l 0-a.o) (1/2))) := by
  intro a i hi hi' hf
  obtain ⟨m⟩ := meshes a (1-2*a.r i) ⟨i, hi, hi', hf, rfl⟩
  exact ⟨m.profiles⟩

/-- The geometric conclusion for an arbitrary threshold and anchor.
The metric argument ranges over the rescalings of the original space. -/
theorem oneArm_of_meshes (h : ∀ m : PseudoMetricSpace V, @HasArmMeshes V m) :
    OneArm V :=
  oneArm_of_normalized (fun m => @normalized_of_meshes V m (h m))

end OrdinalMST.Window
