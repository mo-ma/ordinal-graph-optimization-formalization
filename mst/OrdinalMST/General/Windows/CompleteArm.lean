import OrdinalMST.General.Windows.FrontMeshes
import OrdinalMST.General.Windows.ProfileCuts
import OrdinalMST.General.Windows.SumBudget

/-!
# The deferred one-arm estimate

We first prescribe the finite cuts for the common area budget. Refine
the positive columns and the middle rows together to transfer the loss.
The front-to-positive transfer then prescribes a list of sufficient front
cuts. These can all be imposed while choosing the front and back meshes
together for the last transfer.
-/

namespace OrdinalMST.Window

open Balance

variable {V : Type*} [PseudoMetricSpace V]

namespace Arm

variable {a : Arm V} {z U : ℝ}

/-- The back rows are used only before the boundary saturates. In either
case the front mesh can meet every requested additional cut. -/
private theorem choose_front (a : Arm V) (z U : ℝ) (hz : 1/2 ≤ z)
    (hM : 2*z-1 ≤ a.boundary z U) (js bs : List ℝ) :
    ∃ t : Mesh 0 (2*z-1), (∀ x ∈ js, t.Cut x) ∧
      (a.boundary z U < 3*z-1 →
        ∃ r : Mesh 0 (3*z-1-a.boundary z U), (∀ x ∈ bs, r.Cut x) ∧
          r.eval (fun x => max
            (a.extend (a.Q z U) (a.boundary z U+x)-(1+(a.boundary z U+x))/3) 0) ≤
          t.eval (fun x => max (a.P z U x - max (a.boundary z U-x) ((1+x)/2)) 0)) := by
  by_cases h : a.boundary z U < 3*z-1
  · obtain ⟨t, r, ht, hr, transfer⟩ :=
      exists_back_mesh a z U _ hz hM h.le rfl js bs
    exact ⟨t, ht, fun _ => ⟨r, hr, transfer⟩⟩
  · obtain ⟨t, ht⟩ := Mesh.exists_cut js (show 0 ≤ 2*z-1 by linarith)
    exact ⟨t, ht, fun h' => (h h').elim⟩

/-- All three slice transfers hold on the same family of meshes. Each
prescribed list of cuts is used before the corresponding mesh is chosen. -/
theorem active_pass (w : First a U) (hz0 : 1/2 ≤ z) (hz : z ≤ 713/1000)
    (hu : 2*z-1 < U) :
    ∃ p : Pass w hz, ∀ h : 2*z-1 < U, a.boundary z U < 3*z-1 →
      Nonempty (TailMesh (p.neg h)) := by
  let M := a.boundary z U
  let D := U+z-a.farBoundary z U
  let cap := min M (3*z-1)
  have hum : U ≤ M := (boundary_bounds w.keep w.pos w.scale hz).1
  obtain ⟨ks, js, ls, bs, budget⟩ := sum_budget w hz0 hz hu
  obtain ⟨mc, cm⟩ := mkMiddleCuts (U-(2*z-1)) (M-U) D
  obtain ⟨bc, cb⟩ := mkBackCuts (3*z-1-M) (M-U) D
  obtain ⟨l, q, hl, hq, _, transferL⟩ :=
    exists_loss_exchange w hz0 hz hu.le ks ((U-z) :: (mc ++ ls))
  obtain ⟨m, r, cuts, hm, hr, transferF⟩ :=
    exists_front_exchange a z U hz0 (by linarith only [hz]) (z :: ks)
  let grid : PositiveMesh z := ⟨l, m, r, hr _ (List.mem_cons_self ..)⟩
  have gridCuts : ∀ k ∈ ks, grid.l.Cut k ∧ grid.m.Cut k ∧ grid.r.Cut k :=
    fun k hk => ⟨hl k hk, hm _ (List.mem_cons_of_mem _ hk), hr _ (List.mem_cons_of_mem _ hk)⟩
  obtain ⟨t, ht, back⟩ := choose_front a z U hz0 (hu.le.trans hum)
    (2*(cap-1/2)/3 :: (cap-z) :: (cuts ++ js)) (bc ++ bs)
  let f : FrontMesh z cap :=
    ⟨t, ht _ (List.mem_cons_self ..), ht _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))⟩
  have ht' : ∀ k ∈ cuts ++ js, t.Cut k :=
    fun k hk => ht _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hk))
  have hq' : ∀ k ∈ mc ++ ls, q.Cut k :=
    fun k hk => hq _ (List.mem_cons_of_mem _ hk)
  obtain ⟨hfront, htail⟩ := budget grid f q gridCuts
    (fun k hk => ht' _ (List.mem_append.mpr (.inr hk)))
    (fun k hk => hq' _ (List.mem_append.mpr (.inr hk)))
  let n : NegativeMesh a hz (grid.profile w hz) :=
    ⟨f, q, hq _ (List.mem_cons_self ..), transferL,
      transferF t (fun k hk => ht' _ (List.mem_append.mpr (.inl hk))), hfront⟩
  let p : Pass w hz := ⟨grid, fun h => (not_le_of_gt hu h).elim, fun _ => n⟩
  refine ⟨p, ?_⟩
  intro _ hM
  obtain ⟨b, hb, transferB⟩ := back hM
  change Nonempty (TailMesh n)
  refine ⟨⟨cm q (fun k hk => hq' _ (List.mem_append.mpr (.inl hk))), b,
    cb b (fun k hk => hb _ (List.mem_append.mpr (.inl hk))), ?_,
    htail b (fun k hk => hb _ (List.mem_append.mpr (.inr hk)))⟩⟩
  change b.eval (fun x => max (a.extend (a.Q z U) (M+x)-(1+(M+x))/3) 0) ≤
    t.eval (fun x => max (a.P z U x - max (min M (3*z-1)-x) ((1+x)/2)) 0)
  rw [min_eq_left (show M ≤ 3*z-1 from hM.le)]
  exact transferB

/-- The first pass might have no negative rows. If it does have some,
its front mesh suffices, so the associated tail can be discarded. -/
theorem pass (w : First a U) (hz0 : 1/2 ≤ z) (hz : z ≤ 713/1000) :
    Nonempty (Pass w hz) := by
  rcases le_or_gt U (2*z-1) with h | h
  · exact pass_of_small w hz0 hz h
  · obtain ⟨p, _⟩ := active_pass w hz0 hz h
    exact ⟨p⟩

end Arm

theorem active_arm_meshes (V : Type*) [PseudoMetricSpace V] : HasActiveArmMeshes V := by
  intro a U w hu
  have he : Real.sqrt (1/2)^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt (1/2) ≤ 713/1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hl : 1/2 ≤ Real.sqrt (1/2) := by
    by_contra! hlt
    have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt.le 2
    linarith only [ht, he]
  obtain ⟨first⟩ := Arm.pass w (z := 713/1000) (by norm_num) le_rfl
  obtain ⟨second, tail⟩ := Arm.active_pass w hl hs hu
  exact ⟨⟨_, he, hs, first, second, fun _ h hm => tail h hm⟩⟩

/-- The deferred one-sided empty-window estimate for every pseudometric,
with no further assumptions on the geometry or on the partitions. -/
theorem oneArm (V : Type*) [PseudoMetricSpace V] : OneArm V :=
  oneArm_of_active_meshes (fun m => @active_arm_meshes V m)

end OrdinalMST.Window
