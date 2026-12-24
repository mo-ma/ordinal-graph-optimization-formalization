import OrdinalMST.General.Windows.Depth
import Mathlib.Data.Real.Sqrt
import OrdinalMST.General.Windows.ArmMeshes

/-!
# Exact budget for normalized arm rows

Choose a finite common refinement for the two slice descriptions and the
strip boundaries. The total excess equals twice the arm area. In particular
a positive partition always exists with excess bounded by this amount, and
there is a complete pass when the negative correction is unnecessary.
-/

noncomputable section
namespace OrdinalMST.Window.Arm

open OrdinalMST.Balance

variable {V : Type*} [PseudoMetricSpace V] {a : Arm V} {U z : ℝ}

/-- All finite breakpoints needed to evaluate the depth. -/
def depthBreaks (a : Arm V) : List ℝ :=
  1/2 :: (((List.range (a.n+1)).map a.l) ++ ((List.range (a.n+1)).map a.r))

theorem depthCuts_of_list (Y : Mesh a.o 1) (hc : ∀ t ∈ a.depthBreaks, Y.Cut t) :
    DepthCuts a Y := by
  refine ⟨?_, ?_, hc _ (List.mem_cons_self ..)⟩
  · intro i hi
    exact hc _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl
      (List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩))))
  · intro i hi
    exact hc _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr
      (List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩))))

def excess (a : Arm V) (z U x : ℝ) : ℝ :=
  rowExcess z (a.vert z U x) (a.horiz z U x) (a.depth x)

/-- Exact cancellation on every sufficiently fine partition. -/
theorem excess_budget (a : Arm V) (z U : ℝ) (hz : 0 ≤ z) :
    ∃ ks : List ℝ, ∀ Y : Mesh a.o 1, (∀ t ∈ ks, Y.Cut t) →
      Y.eval (a.excess z U) = 2 * a.normalizedArea := by
  obtain ⟨js, hj⟩ := a.row_cancellation z U hz
  refine ⟨js ++ a.depthBreaks, ?_⟩
  intro Y hy
  have hrow := hj Y (fun t ht => hy t (List.mem_append.mpr (Or.inl ht))) a.depth
  have hd := depth_integral Y (depthCuts_of_list Y
    (fun t ht => hy t (List.mem_append.mpr (Or.inr ht))))
  rw [hd] at hrow
  exact hrow

private lemma positive_agree (a : Arm V) (z U : ℝ) {u v : ℝ}
    (q : Mesh u v) (hu : 0 ≤ u) (hv : v ≤ 1) :
    q.eval (a.excess z U) =
      q.eval (fun x => rowExcess z (a.vert z U x) (1-x) (a.depth x)) := by
  have h (x : ℝ) (hx : u < x) (hx' : x < v) :
      a.excess z U x = rowExcess z (a.vert z U x) (1-x) (a.depth x) := by
    rw [excess, a.horiz_pos z U (hu.trans_lt hx) (hx'.le.trans hv)]
  exact le_antisymm (q.mono (fun x hl hr => (h x hl hr).le))
    (q.mono (fun x hl hr => (h x hl hr).ge))

/-- Select a positive mesh with any extra cuts. The same partition
identity holds after adjoining any negative mesh containing the shared
list of cuts. This form is useful also for the full three-range argument. -/
theorem positive_budget (w : First a U) (hz0 : 1/2 ≤ z) (hz : z ≤ 713/1000) :
    ∃ ks : List ℝ, ∀ extra : List ℝ, ∃ p : PositiveMesh z,
      (∀ t ∈ extra, p.l.Cut t ∧ p.m.Cut t ∧ p.r.Cut t) ∧
      ∀ n : Mesh a.o 0, (∀ t ∈ ks, n.Cut t) →
        n.eval (a.excess z U) + (p.profile w hz).excess = 2*a.normalizedArea := by
  obtain ⟨ks, hk⟩ := a.excess_budget z U (by linarith)
  refine ⟨ks, ?_⟩
  intro extra
  obtain ⟨l, hl⟩ := Mesh.exists_cut (extra ++ ks) (show 0 ≤ 1-z by linarith)
  obtain ⟨m, hm⟩ := Mesh.exists_cut (extra ++ ks) (show 1-z ≤ 1/2 by linarith)
  obtain ⟨r, hr⟩ := Mesh.exists_cut (z :: (extra ++ ks)) (show (1:ℝ)/2 ≤ 1 by norm_num)
  have cuts (t : ℝ) (ht : t ∈ extra ++ ks) : l.Cut t ∧ m.Cut t ∧ r.Cut t :=
    ⟨hl t ht, hm t ht, hr t (List.mem_cons_of_mem _ ht)⟩
  refine ⟨⟨l, m, r, hr z (List.mem_cons_self ..)⟩, ?_, ?_⟩
  · exact fun t ht => cuts t (List.mem_append.mpr (Or.inl ht))
  intro n hn
  have h := hk (n.split ((l.split m).split r)) (by
    intro t ht
    obtain ⟨h₁,h₂,h₃⟩ := cuts t (List.mem_append.mpr (Or.inr ht))
    exact ⟨hn t ht, ⟨h₁,h₂⟩, h₃⟩)
  rw [Mesh.eval, Mesh.eval, Mesh.eval,
      a.positive_agree z U l le_rfl (by linarith),
      a.positive_agree z U m (by linarith) (by linarith),
      a.positive_agree z U r (by norm_num) le_rfl] at h
  exact h

/-- No exchange hypotheses are needed if U ≤ 2z−1. -/
theorem pass_of_small (w : First a U) (hz0 : 1/2 ≤ z) (hz : z ≤ 713/1000)
    (hu : U ≤ 2*z-1) : Nonempty (Pass w hz) := by
  obtain ⟨ks, get⟩ := positive_budget w hz0 hz
  obtain ⟨p, _, hp⟩ := get []
  obtain ⟨n, hn⟩ := Mesh.exists_cut ks a.anchor
  have hh : 0 ≤ n.eval (a.excess z U) := n.nonneg (fun x _ hx =>
    (le_max_right _ _).trans (a.row_excess U hz (hx.le.trans zero_le_one)))
  exact ⟨⟨p, fun _ => by linarith only [hh, hp n hn],
    fun h => False.elim ((not_lt.mpr hu) h)⟩⟩

/-- The normalized area bound for every arm in the no-loss range. -/
theorem no_loss_area (w : First a U) (hu : U ≤ 2*(713/1000)-1) :
    1/8 ≤ a.normalizedArea := by
  obtain ⟨s⟩ := pass_of_small w (by norm_num) le_rfl hu
  linarith only [s.profile.p.simple hu, s.profile.budget]

end OrdinalMST.Window.Arm
end


namespace OrdinalMST.Window

variable {V : Type*} [PseudoMetricSpace V]

/-- Mesh obligation above the smaller cutoff. -/
def HasActiveArmMeshes (V : Type*) [PseudoMetricSpace V] : Prop :=
  ∀ (a : Arm V) (U : ℝ) (w : Arm.First a U), 2*Real.sqrt (1/2)-1 < U →
    Nonempty (Arm.Meshes w)

/-- Below the second cutoff both passes use only positive rows. -/
theorem meshes_of_active (h : HasActiveArmMeshes V) : HasArmMeshes V := by
  intro a U w
  rcases lt_or_ge (2*Real.sqrt (1/2)-1) U with hu | hu
  · exact h a U w hu
  have he : Real.sqrt (1/2)^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt (1/2) ≤ 713/1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hl : 1/2 ≤ Real.sqrt (1/2) := by
    by_contra! hlt
    have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt.le 2
    linarith only [ht, he]
  obtain ⟨f⟩ := Arm.pass_of_small w (z := 713/1000) (by norm_num) le_rfl (by linarith)
  obtain ⟨g⟩ := Arm.pass_of_small w hl hs hu
  exact ⟨⟨_, he, hs, f, g, fun _ ht _ => False.elim ((not_lt.mpr hu) ht)⟩⟩

/-- Only arms past the smaller of the two cutoffs require further
partition and exchange arguments. -/
theorem oneArm_of_active_meshes
    (h : ∀ m : PseudoMetricSpace V, @HasActiveArmMeshes V m) : OneArm V :=
  oneArm_of_meshes (fun m => @meshes_of_active V m (h m))

end OrdinalMST.Window
