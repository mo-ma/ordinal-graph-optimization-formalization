import OrdinalMST.Plane.PlanePrice

/-! # A witness for the walk saving at a chord -/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical
variable {V : Type*} [PseudoMetricSpace V] (σ : Scan V) (S : Finset (V × V))

def Fits (p : V → ℝ) (e : V × V) : Prop := |p e.2 - p e.1| ≤ w e

theorem fits_dist (a : V) (e : V × V) : Fits (dist a) e := by
  unfold Fits w
  rw [dist_comm e.1 e.2, dist_comm a e.2, dist_comm a e.1]
  exact abs_dist_sub_le _ _ _

theorem fits_neg {p : V → ℝ} {e : V × V} (h : Fits p e) :
    Fits (fun i => -p i) e := by
  simpa only [Fits, neg_sub_neg, abs_sub_comm (p e.1)] using h

theorem swap_join {e f : V × V} (h : joins σ e f) : joins σ e f.swap :=
  ⟨h.1.symm σ.legal, fun bad => h.2 (bad.symm σ.legal)⟩

theorem unique_join {e f : V × V} (he : e ∈ chords σ S) (hf : f ∈ chords σ S)
    (hj : joins σ e f) : f = e := by
  have h : joins σ f f := ⟨Relation.ReflTransGen.single (Nat.lt_succ_self _), chord_acc σ S hf⟩
  exact rank_inj σ (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp he).1
    (joining_rank σ h hj)

theorem not_tree {e : V × V} (he : e ∈ chords σ S) : e ∉ S := by
  intro h
  have hh := pay_ge σ S (e := e) h
    ⟨Relation.ReflTransGen.single (Nat.lt_succ_self _), chord_acc σ S he⟩
  have pos : 0 < gap σ S e := (Finset.mem_filter.mp he).2
  linarith only [pos, chord_gap σ S he, hh]

/-- Farther than an ordinary distance function only inside the component
at the second endpoint. -/
def raiseAt (e : V × V) (v : V) : ℝ :=
  if Before σ.rank (σ.rank e.1 e.2) e.2 v then
    max (dist e.1 v) (w e + gap σ S e - dist e.2 v)
  else dist e.1 v

theorem raised {e : V × V} (he : e ∈ chords σ S) :
    raiseAt σ S e e.2 - raiseAt σ S e e.1 = w e + gap σ S e := by
  have ha := chord_acc σ S he
  have hn : ¬ Before σ.rank (σ.rank e.1 e.2) e.2 e.1 :=
    fun b => ha (b.symm σ.legal)
  have hg : 0 ≤ gap σ S e := le_max_right _ _
  simp only [raiseAt, if_pos (Before.refl _ _ _), if_neg hn, dist_self, sub_zero]
  exact max_eq_right (le_add_of_nonneg_right hg)

theorem raise_step {e : V × V} (he : e ∈ chords σ S) (u v : V)
    (h : joins σ e (u,v) → dist u v ≤ pay σ S e) :
    raiseAt σ S e v ≤ raiseAt σ S e u + dist u v := by
  let k := σ.rank e.1 e.2
  have ha := chord_acc σ S he
  have base : dist e.1 u ≤ raiseAt σ S e u := by
    unfold raiseAt
    split
    · exact le_max_left _ _
    · exact le_rfl
  have ord : dist e.1 v ≤ raiseAt σ S e u + dist u v :=
    (dist_triangle _ u _).trans (add_le_add_right base _)
  by_cases hv : Before σ.rank k e.2 v
  · rw [raiseAt, if_pos hv]
    refine max_le ord ?_
    have ty := dist_triangle e.2 v u
    rw [dist_comm v u] at ty
    by_cases hu : Before σ.rank k e.2 u
    · have hy : w e + gap σ S e - dist e.2 u ≤ raiseAt σ S e u := by
        rw [raiseAt, if_pos hu]
        exact le_max_right _ _
      linarith only [hy, ty]
    have yu : w e ≤ dist e.2 u := by
      unfold w
      rw [dist_comm]
      apply outside σ (ha.symm σ.legal)
      rwa [σ.legal.symm e.2 e.1]
    by_cases hx : Before σ.rank k e.1 u
    · have join : Before σ.rank (k+1) e.1 e.2 := Relation.ReflTransGen.single (Nat.lt_succ_self _)
      have hw := h ⟨((hx.symm σ.legal).mono (Nat.le_succ k)).trans
        (join.trans (hv.mono (Nat.le_succ k))), fun a => hu (hv.trans (a.symm σ.legal))⟩
      have xv : w e ≤ dist e.1 v := outside σ ha (fun b => ha.disjoint σ.legal b hv)
      linarith only [ord, hw, ty, yu, xv, chord_gap σ S he]
    · have xu : w e ≤ dist e.1 u := outside σ ha hx
      linarith only [base, xu, yu, ty, chord_gap σ S he, pay_nn σ S e]
  · rw [raiseAt, if_neg hv]
    exact ord

theorem raise_fits {e f : V × V} (he : e ∈ chords σ S)
    (h : joins σ e f → w f ≤ pay σ S e) : Fits (raiseAt σ S e) f := by
  have step := raise_step σ S he f.1 f.2 h
  have rev := raise_step σ S he f.2 f.1 (fun hj => by
    rw [dist_comm]
    exact h (swap_join σ hj))
  unfold Fits w
  rw [dist_comm f.2 f.1] at rev
  exact abs_le.mpr ⟨by linarith only [rev], by linarith only [step]⟩

end OrdinalMST.Plane
end
