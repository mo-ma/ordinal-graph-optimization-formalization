import OrdinalMST.General.Windows.ArmBudget

/-!
# Budgets on separate row ranges

The positive, front, middle and back partitions may be chosen independently.
Pull the common integration breakpoints back to the four coordinate
systems. Then reflect or translate the resulting partitions, inserting
cuts in the omitted ranges. The excess is nonnegative on those ranges.
The back contribution is extended by zero if its domain extends past
the start of the arm.
-/

noncomputable section

namespace OrdinalMST.Balance.Mesh

variable {a b a' b' p : ℝ}

/-- Translate a partition by d and push its cuts forward with it. -/
theorem translated (q : Mesh a b) (d : ℝ) (ha : a' = d+a) (hb : b' = d+b) :
    ∃ r : Mesh a' b', (∀ t, q.Cut (t-d) → r.Cut t) ∧
      ∀ f : ℝ → ℝ, r.eval f = q.eval (fun x => f (d+x)) := by
  induction q generalizing a' b' with
  | @segment x y h =>
    refine ⟨segment (by linarith), ?_, ?_⟩
    · intro t ht
      rcases ht with ht | ht
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    · intro f
      rw [eval, eval, show b'-a' = y-x by linarith, show (a'+b')/2 = d+(x+y)/2 by linarith]
  | @split x y z l r ih jh =>
    obtain ⟨u, hu, su⟩ := ih ha (rfl : d+y = d+y)
    obtain ⟨v, hv, sv⟩ := jh (rfl : d+y = d+y) hb
    refine ⟨u.split v, fun t ht => ⟨hu t ht.1, hv t ht.2⟩, ?_⟩
    intro f
    rw [eval, eval, su, sv]

/-- Reverse the order of the subintervals using x ↦ d − x. -/
theorem reflected (q : Mesh a b) (d : ℝ) (ha : a' = d-b) (hb : b' = d-a) :
    ∃ r : Mesh a' b', (∀ t, q.Cut (d-t) → r.Cut t) ∧
      ∀ f : ℝ → ℝ, r.eval f = q.eval (fun x => f (d-x)) := by
  induction q generalizing a' b' with
  | @segment x y h =>
    refine ⟨segment (by linarith), ?_, ?_⟩
    · intro t ht
      rcases ht with ht | ht
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · intro f
      rw [eval, eval, show b'-a' = y-x by linarith, show (a'+b')/2 = d-(x+y)/2 by linarith]
  | @split x y z l r ih jh =>
    obtain ⟨u, hu, su⟩ := ih (rfl : d-y = d-y) hb
    obtain ⟨v, hv, sv⟩ := jh ha (rfl : d-y = d-y)
    refine ⟨v.split u, fun t ht => ⟨hv t ht.2, hu t ht.1⟩, ?_⟩
    intro f
    rw [eval, eval, su, sv, add_comm]

/-- Disassemble a partition along one of its cuts. Each new partition
retains all the other cuts, including those beyond its own interval. -/
theorem split_at_cut (q : Mesh a b) (hp : q.Cut p) (ha : a ≤ p) (hb : p ≤ b) :
    ∃ l : Mesh a p, ∃ r : Mesh p b, (∀ t, q.Cut t → l.Cut t ∧ r.Cut t) ∧
      ∀ f : ℝ → ℝ, q.eval f = l.eval f + r.eval f := by
  induction q with
  | @segment x y h =>
    refine ⟨segment ha, segment hb, ?_, ?_⟩
    · intro t ht
      rcases ht with ht | ht
      · exact ⟨Or.inl ht, Or.inl (ht.trans ha)⟩
      · exact ⟨Or.inr (hb.trans ht), Or.inr ht⟩
    · intro f
      rcases hp with hp | hp
      · simp [eval, le_antisymm ha hp]
      · simp [eval, le_antisymm hb hp]
  | @split x y z l r ih jh =>
    rcases le_total p y with h | h
    · obtain ⟨u, v, hc, he⟩ := ih hp.1 ha h
      refine ⟨u, v.split r, ?_, ?_⟩
      · intro t ht
        exact ⟨(hc t ht.1).1, (hc t ht.1).2, ht.2⟩
      · intro f
        rw [eval, eval, he, add_assoc]
    · obtain ⟨u, v, hc, he⟩ := jh hp.2 h hb
      refine ⟨l.split u, v, ?_, ?_⟩
      · intro t ht
        exact ⟨⟨ht.1, (hc t ht.2).1⟩, (hc t ht.2).2⟩
      · intro f
        rw [eval, eval, he, add_assoc]

/-- Integrating zero past a cut costs nothing. For a shorter partition
one may simply append the missing portion of the domain, provided f ≥ 0. -/
theorem extend_right (q : Mesh a b) (ha : a ≤ p) (hp : q.Cut p)
    {ks : List ℝ} (hc : ∀ t ∈ ks, q.Cut t)
    {f : ℝ → ℝ} (hf : ∀ t, a < t → t < p → 0 ≤ f t) :
    ∃ r : Mesh a p, (∀ t ∈ ks, r.Cut t) ∧
      q.eval (fun t => if t ≤ p then f t else 0) ≤ r.eval f := by
  rcases le_total b p with h | h
  · obtain ⟨extra, he⟩ := Mesh.exists_cut ks h
    refine ⟨q.split extra, fun t ht => ⟨hc t ht, he t ht⟩, ?_⟩
    rw [eval]
    apply le_add_of_le_of_nonneg
    · apply q.mono
      intro t _ ht
      exact le_of_eq (if_pos (ht.le.trans h))
    · exact extra.nonneg (fun t ht ht' => hf t (q.ordered.trans_lt ht) ht')
  · obtain ⟨l, r, hcuts, splitSum⟩ := q.split_at_cut hp ha h
    refine ⟨l, fun t ht => (hcuts t (hc t ht)).1, ?_⟩
    rw [splitSum]
    have hl : l.eval (fun t => if t ≤ p then f t else 0) ≤ l.eval f :=
      l.mono (fun t _ ht => le_of_eq (if_pos ht.le))
    have hr : r.eval (fun t => if t ≤ p then f t else 0) ≤ r.eval (fun t => 0*t+0) := by
      apply r.mono
      intro t ht _
      simp [not_le.mpr ht]
    rw [r.affine] at hr
    linarith only [hl, hr]

end OrdinalMST.Balance.Mesh

namespace OrdinalMST.Window.Arm

open OrdinalMST.Balance

variable {V : Type*} [PseudoMetricSpace V] {a : Arm V} {U z : ℝ}

/-- Positive horizontal lengths equal 1 − x, so the integrands agree
on the interiors of each of the three positive ranges. -/
private theorem agree (a : Arm V) (z U : ℝ) {u v : ℝ} (q : Mesh u v)
    (hu : 0 ≤ u) (hv : v ≤ 1) :
    q.eval (a.excess z U) =
      q.eval (fun x => rowExcess z (a.vert z U x) (1-x) (a.depth x)) := by
  have he (x : ℝ) (hx : u < x) (hx' : x < v) :
      a.excess z U x = rowExcess z (a.vert z U x) (1-x) (a.depth x) := by
    rw [excess, a.horiz_pos z U (hu.trans_lt hx) (hx'.le.trans hv)]
  exact le_antisymm (q.mono (fun x hl hr => (he x hl hr).le))
    (q.mono (fun x hl hr => (he x hl hr).ge))

/-- The two axes are sampled in the coordinate x on [0,1] and t = −x
on [0,−o]. Any two meshes with the prescribed breakpoints work. -/
theorem axes_budget (w : First a U) (hz0 : 1/2 ≤ z) (hz : z ≤ 713/1000) :
    ∃ ks js : List ℝ, ∀ (p : PositiveMesh z) (n : Mesh 0 (-a.o)),
      (∀ t ∈ ks, p.l.Cut t ∧ p.m.Cut t ∧ p.r.Cut t) →
      (∀ t ∈ js, n.Cut t) →
      (p.profile w hz).excess + n.eval (a.negativeExcess z U) = 2*a.normalizedArea := by
  obtain ⟨ks, hks⟩ := a.excess_budget z U (by linarith)
  refine ⟨ks, ks.map (fun t => 0-t), ?_⟩
  intro p n hp hn
  obtain ⟨r, hr, hval⟩ := n.reflected 0 (show a.o = 0 - -a.o by ring) (show (0:ℝ) = 0-0 by ring)
  have total := hks (r.split ((p.l.split p.m).split p.r)) (by
    intro t ht
    obtain ⟨hl, hm, hright⟩ := hp t ht
    have hr' := hr t (hn (0-t) (List.mem_map.mpr ⟨t, ht, rfl⟩))
    exact ⟨hr', ⟨hl, hm⟩, hright⟩)
  rw [Mesh.eval, Mesh.eval, Mesh.eval, hval,
    a.agree z U p.l le_rfl (by linarith),
    a.agree z U p.m (by linarith) (by linarith),
    a.agree z U p.r (by norm_num) le_rfl, add_comm] at total
  simp only [zero_sub] at total
  exact total

private theorem neg_nonneg (a : Arm V) (U : ℝ) (hz : z ≤ 713/1000)
    (t : ℝ) (ht : 0 < t) : 0 ≤ a.negativeExcess z U t :=
  (le_max_right _ _).trans (a.row_excess U hz (by linarith : -t ≤ 1))

/-- Select cuts for all four sets of row coordinates. The omitted
intervals contribute nonnegative excess. Their arbitrary subdivisions
are independent of the meshes in the conclusion. -/
theorem sum_budget (w : First a U) (hz0 : 1/2 ≤ z) (hz : z ≤ 713/1000)
    (hu : 2*z-1 < U) :
    ∃ ks js ls bs : List ℝ, ∀ (p : PositiveMesh z)
      (f : FrontMesh z (min (a.boundary z U) (3*z-1))) (q : Mesh 0 (U-(2*z-1))),
      (∀ t ∈ ks, p.l.Cut t ∧ p.m.Cut t ∧ p.r.Cut t) →
      (∀ t ∈ js, f.q.Cut t) →
      (∀ t ∈ ls, q.Cut t) →
      (p.profile w hz).excess + (f.profile hz).excess ≤ 2*a.normalizedArea ∧
        ∀ r : Mesh 0 (3*z-1-a.boundary z U), (∀ t ∈ bs, r.Cut t) →
        (p.profile w hz).excess + (f.profile hz).excess +
          q.eval (fun v => a.negativeExcess z U (U-v)) +
          r.eval (fun x => a.extend (a.negativeExcess z U) (a.boundary z U+x)) ≤
            2*a.normalizedArea := by
  let M := a.boundary z U
  obtain ⟨hum, hmo⟩ := boundary_bounds w.keep w.pos w.scale hz
  obtain ⟨ks, js, initial⟩ := axes_budget w hz0 hz
  let ls := js.map (fun t => U-t)
  let bs := (-a.o-M) :: js.map (fun t => t-M)
  refine ⟨ks, js, ls, bs, ?_⟩
  intro p f q hp hf hq
  have hb : 0 ≤ 2*z-1 := by linarith
  have hpU := hb.trans_lt hu
  have hpM : 0 ≤ M := hpU.le.trans hum
  constructor
  · obtain ⟨tail, ht⟩ := Mesh.exists_cut js (hu.le.trans (hum.trans hmo))
    have h := initial p (f.q.split tail) hp (fun t h => ⟨hf t h, ht t h⟩)
    rw [Mesh.eval] at h
    change (p.profile w hz).excess + f.q.eval (a.negativeExcess z U) ≤ _
    have hn := tail.nonneg (fun t h1 _ => a.neg_nonneg U hz t (hb.trans_lt h1))
    linarith only [h, hn]
  intro r hr
  obtain ⟨mid, hmid, emid⟩ := q.reflected U
    (show 2*z-1 = U-(U-(2*z-1)) by ring) (show U = U-0 by ring)
  have cmid : ∀ t ∈ js, mid.Cut t := fun t ht =>
    hmid t (hq (U-t) (List.mem_map.mpr ⟨t, ht, rfl⟩))
  obtain ⟨gap, cgap⟩ := Mesh.exists_cut js hum
  obtain ⟨back, hback, eback⟩ := r.translated M
    (show M = M+0 by ring) (show 3*z-1 = M+(3*z-1-M) by ring)
  have cb : ∀ t ∈ js, back.Cut t := fun t ht =>
    hback t (hr (t-M) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
  have cbo : back.Cut (-a.o) := hback _ (hr _ (List.mem_cons_self ..))
  obtain ⟨tail, ctail, etail⟩ := back.extend_right hmo cbo cb
    (f := a.negativeExcess z U) (fun t ht _ => a.neg_nonneg U hz t (hpM.trans_lt ht))
  have all := initial p (((f.q.split mid).split gap).split tail) hp (by
    intro t ht
    exact ⟨⟨⟨hf t ht, cmid t ht⟩, cgap t ht⟩, ctail t ht⟩)
  have hg := gap.nonneg (fun t ht _ => a.neg_nonneg U hz t (hpU.trans ht))
  rw [Mesh.eval, Mesh.eval, Mesh.eval, emid] at all
  rw [eback] at etail
  change r.eval (fun x => a.extend (a.negativeExcess z U) (a.boundary z U+x)) ≤
    tail.eval (a.negativeExcess z U) at etail
  change (p.profile w hz).excess + f.q.eval (a.negativeExcess z U) +
    q.eval (fun v => a.negativeExcess z U (U-v)) +
    r.eval (fun x => a.extend (a.negativeExcess z U) (a.boundary z U+x)) ≤ _
  linarith only [all, hg, etail]

end OrdinalMST.Window.Arm
end
