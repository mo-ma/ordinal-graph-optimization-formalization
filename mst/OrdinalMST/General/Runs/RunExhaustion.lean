import OrdinalMST.General.Runs.RunWitness
import OrdinalMST.General.Potential.Resources

/-!
# Exhausting one live run

Every geometric violation at or below the height produces an admissible
shortening of the run. Strict progress is measured by the finite set of
ordered pairs whose inner gaps can still be shortened. The same sequence
of cuts drives the interval, component-potential and chain-span updates.
-/

noncomputable section

namespace OrdinalMST.Shortening

variable {I V : Type*} [LinearOrder I] [PseudoMetricSpace V]

/-- The full list, first and last indices, attachments, and end weights
stay fixed while shortcuts are taken. The retained sublist, heights and
energies evolve. The index map p is used only through position n. -/
structure Active (site : I → V) (att : V → ℝ) (xs : List I)
    (a b : I) (L R H : ℝ) where
  geom : State I
  n : ℕ
  p : ℕ → I
  E : ℝ
  h : ℝ
  good : Good site geom
  kept : ∀ i ≤ n, geom.kept (p i)
  increasing : Monotone p
  beginAt : p 0 = a
  endAt : p n = b
  first : geom.width a = 0
  last : geom.width b = 0
  history : RunHistory att (geom.occurrences site xs) L R
    (stripArea (geom.left ∘ p) (geom.right ∘ p) n) E H h

namespace Active

variable {site : I → V} {att : V → ℝ} {xs : List I} {a b : I} {L R H : ℝ}

local notation "Frame" => Active site att xs a b L R H

def run (r : Frame) : Run := r.history.toRun

theorem ordered (r : Frame) : a ≤ b := by
  exact r.beginAt.ge.trans ((r.increasing (Nat.zero_le r.n)).trans_eq r.endAt)

/-- Include the incident edge on the left in the length of the piece. -/
def piece (r : Frame) (i : I) (hi : i ≤ a) (top : V) (bottom : Bool) : Piece V where
  top := top
  prev := site i
  last := site b
  span := r.geom.span i b
  covers := r.good.outer (hi.trans r.ordered)
  bottom := bottom

/-- Actual geometric modifications whose projection satisfies the height
potential rule. The index interval bounds record where the shortcut lies. -/
structure Move (r : Frame) (c : Cut I) (t : Frame) : Prop where
  valid : Valid site r.geom c
  update : t.geom = r.geom.shorten c
  lo : a ≤ c.a
  hi : c.b ≤ b
  shorter : r.run.Shortens t.run c.δ

/-- Construct the next live run from an eligible pair at retained
positions i and j. The shortcut size is fixed by the old inner gap. -/
theorem can_move (r : Frame) (hinj : Function.Injective site) {i j : ℕ}
    (hij : i < j) (hj : j ≤ r.n)
    (bad : dist (site (r.p i)) (site (r.p j)) < r.geom.gap (r.p i) (r.p j))
    (eligible : threshold site r.geom (r.p i) (r.p j) ≤ r.h) :
    ∃ c t, Move r c t := by
  have hlt : r.p i < r.p j := by
    apply lt_of_le_of_ne (r.increasing hij.le)
    intro he
    rw [he, dist_self] at bad
    unfold State.gap at bad
    linarith only [bad, r.good.ordered (r.p j)]
  let c : Cut I := ⟨r.p i, r.p j,
    r.geom.gap (r.p i) (r.p j) - dist (site (r.p i)) (site (r.p j))⟩
  have hc : Valid site r.geom c :=
    ⟨r.kept i (hij.le.trans hj), r.kept j hj, hlt, sub_pos.mpr bad, rfl⟩
  have hlo : a ≤ c.a := r.beginAt.ge.trans (r.increasing (Nat.zero_le i))
  have hhi : c.b ≤ b := (r.increasing hj).trans_eq r.endAt
  have hb : r.p (i + (j-i)) = c.b := by rw [Nat.add_sub_of_le hij.le]
  have hlen : i + (j-i) + (r.n-j) = r.n := by omega
  have hk : ∀ l ≤ i + (j-i) + (r.n-j), r.geom.kept (r.p l) := by
    rw [hlen]
    exact r.kept
  have hr : RunHistory att (r.geom.occurrences site xs) L R
      (stripArea (r.geom.left ∘ r.p) (r.geom.right ∘ r.p) (i + (j-i) + (r.n-j))) r.E H r.h := by
    rw [hlen]
    exact r.history
  obtain ⟨n', q, compressed, z, E', fresh, short⟩ :=
    hc.compressed_history_step r.good hinj xs r.p i (j-i) (r.n-j)
      rfl hb hk r.increasing hr eligible
  have hfirst : (r.geom.shorten c).width a = 0 := by
    rw [hc.width_eq, r.first, Cut.contribution, if_neg (fun h => not_lt.mpr hlo h.1), add_zero]
  have hlast : (r.geom.shorten c).width b = 0 := by
    rw [hc.width_eq, r.last, Cut.contribution, if_neg (fun h => not_lt.mpr hhi h.2), add_zero]
  let t : Frame := {
    geom := r.geom.shorten c
    n := n'
    p := r.p ∘ q
    E := E'
    h := z
    good := hc.good r.good
    kept := compressed.kept
    increasing := r.increasing.comp compressed.mono
    beginAt := by simp only [Function.comp_apply, compressed.first, r.beginAt]
    endAt := by simp only [Function.comp_apply, compressed.last, hlen, r.endAt]
    first := hfirst
    last := hlast
    history := fresh }
  exact ⟨c, t, hc, rfl, hlo, hhi, short⟩

def Exhausted (r : Frame) : Prop :=
  ∀ i j, i < j → j ≤ r.n →
    dist (site (r.p i)) (site (r.p j)) < r.geom.gap (r.p i) (r.p j) →
    r.h < threshold site r.geom (r.p i) (r.p j)

theorem exhausted_of_stop (r : Frame) (hinj : Function.Injective site)
    (stop : ∀ c t, ¬ Move r c t) : r.Exhausted := by
  intro i j hij hj bad
  by_contra hn
  obtain ⟨c, t, hm⟩ := r.can_move hinj hij hj bad (not_lt.mp hn)
  exact stop c t hm

variable {r t : Active site att xs a b L R H} {c : Cut I}

theorem Move.left (step : Move r c t) (i : I) (hi : i ≤ a) :
    t.geom.left i = r.geom.left i := by
  rw [step.update]
  exact if_neg (not_lt.mpr (hi.trans step.lo))

theorem Move.right (step : Move r c t) (i : I) (hi : b ≤ i) :
    t.geom.right i - t.geom.left b = r.geom.right i - r.geom.left b := by
  rw [step.update]
  simp only [State.shorten, if_pos (step.hi.trans hi), if_pos (step.valid.lt.trans_le step.hi)]
  ring

private theorem piece_eq {p q : Piece V} (h₁ : p.top = q.top)
    (h₂ : p.prev = q.prev) (h₃ : p.last = q.last) (h₄ : p.span = q.span)
    (h₅ : p.bottom = q.bottom) : p = q := by
  cases p
  cases q
  simp_all

theorem Move.flow (step : Move r c t) (i : I) (hi : i ≤ a)
    (top : V) (bottom : Bool) (rest : List (Piece V)) :
    Flow (r.piece i hi top bottom :: rest) (t.piece i hi top bottom :: rest) c.δ 0 := by
  have he : t.geom.span i b = r.geom.span i b - c.δ := by
    rw [step.update]
    exact r.geom.span_shrinks (hi.trans step.lo) step.hi
  have cover : dist (r.piece i hi top bottom).prev (r.piece i hi top bottom).last ≤
      (r.piece i hi top bottom).span - c.δ := step.valid.covers r.good (hi.trans step.lo) step.hi
  have hp : t.piece i hi top bottom = (r.piece i hi top bottom).shorten c.δ cover :=
    piece_eq rfl rfl rfl he rfl
  rw [hp]
  exact .shorten cover

/-- The order of cs is most recent cut first, as for the interval trace.
The untouched components, runs and pieces can be supplied afterwards. -/
structure Replay (start finish : Frame) (cs : List (Cut I)) : Prop where
  geometry : Trace site start.geom cs finish.geom
  inside : ∀ c ∈ cs, a ≤ c.a ∧ c.b ≤ b
  left : ∀ i ≤ a, finish.geom.left i = start.geom.left i
  right : ∀ i, b ≤ i →
    finish.geom.right i - finish.geom.left b = start.geom.right i - start.geom.left b
  potential : ∀ (rank : V → V → ℕ) (P : V → V → List Run → Prop)
      (rooted : Bool) (us : List Run) (ds : Forest),
    OrdinalMST.Trace rank P (⟨rooted, start.run :: us⟩ :: ds)
      (⟨rooted, finish.run :: us⟩ :: ds) [] (cs.map Cut.δ).sum 0
  flow : ∀ (i : I) (hi : i ≤ a) (top : V) (bottom : Bool) (rest : List (Piece V)),
    Flow (start.piece i hi top bottom :: rest) (finish.piece i hi top bottom :: rest)
      (cs.map Cut.δ).sum 0

theorem Replay.empty (x : Frame) : Replay x x [] := by
  refine ⟨.nil, ?_, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro c hc
    cases hc
  · intro rank P rooted us ds
    exact .perm (.refl _)
  · intro i hi top bottom rest
    exact .perm (.refl _)

theorem Replay.step {x : Active site att xs a b L R H} {cs : List (Cut I)}
    (prev : Replay x r cs) (step : Move r c t) :
    Replay x t (c :: cs) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [step.update]
    exact .step prev.geometry step.valid
  · intro d hd
    rcases List.mem_cons.mp hd with he | hm
    · subst d
      exact ⟨step.lo, step.hi⟩
    · exact prev.inside d hm
  · exact fun i hi => (step.left i hi).trans (prev.left i hi)
  · exact fun i hi => (step.right i hi).trans (prev.right i hi)
  · intro rank P rooted us ds
    have hnext : OrdinalMST.Trace rank P (⟨rooted, r.run :: us⟩ :: ds)
        (⟨rooted, t.run :: us⟩ :: ds) [] c.δ 0 := .shorten step.shorter
    rw [List.map_cons, List.sum_cons, add_comm]
    simpa only [List.append_nil, add_zero] using
      (prev.potential rank P rooted us ds).seq hnext
  · intro i hi top bottom rest
    rw [List.map_cons, List.sum_cons, add_comm]
    simpa only [add_zero] using (prev.flow i hi top bottom rest).seq
      (step.flow i hi top bottom rest)

theorem replay (moves : Relation.ReflTransGen (fun x y : Frame => ∃ d, Move x d y) r t) :
    ∃ cs, Replay r t cs := by
  induction moves with
  | refl => exact ⟨[], Replay.empty _⟩
  | tail _ hm ih =>
    obtain ⟨cs, prev⟩ := ih
    obtain ⟨d, hd⟩ := hm
    exact ⟨d :: cs, prev.step hd⟩

/-- Exhaustion terminates and the resulting sequence supplies both traces
with exactly the same total length. -/
theorem exhaust_run [Fintype I] (r : Frame) (hinj : Function.Injective site) :
    ∃ t cs, Replay r t cs ∧ t.Exhausted := by
  obtain ⟨t, _, steps, _, stop⟩ := exhaust site (fun u : Frame => u.geom) Move
    (fun _ _ _ h => ⟨h.valid, h.update⟩) r
  obtain ⟨cs, hr⟩ := replay steps
  exact ⟨t, cs, hr, t.exhausted_of_stop hinj stop⟩

/-- The same exterior gaps serve every representative after exhaustion.
No assumption on retention is required for the representative itself. -/
theorem Replay.valid_run {cs : List (Cut I)} (hr : Replay r t cs) (done : t.Exhausted)
    {C : V → Prop} {D : ℝ} {v : I} (hav : a ≤ v) (hvb : v ≤ b)
    (left : ∃ i, i ≤ a ∧ ¬ C (site i) ∧ r.geom.left a - r.geom.left i = L)
    (right : D / 2 ≤ R ∨ ∃ j, b ≤ j ∧ ¬ C (site j) ∧ r.geom.right j - r.geom.left b = R) :
    ValidRun site t.geom t.p t.n v L R D t.h C := by
  refine ⟨t.good, t.kept, t.increasing, ?_, ?_, t.beginAt.le.trans hav,
    hvb.trans t.endAt.ge, ?_, ?_, done⟩
  · rw [t.beginAt]
    exact sub_eq_zero.mp t.first
  · rw [t.endAt]
    exact sub_eq_zero.mp t.last
  · obtain ⟨i, hi, hout, hgap⟩ := left
    refine ⟨i, hi.trans t.beginAt.ge, hout, ?_⟩
    rw [t.beginAt, hr.left a le_rfl, hr.left i hi]
    exact hgap
  · rcases right with hlong | ⟨j, hj, hout, hgap⟩
    · exact Or.inl hlong
    · refine Or.inr ⟨j, t.endAt.le.trans hj, hout, ?_⟩
      rw [t.endAt]
      exact (hr.right j hj).trans hgap

/-- The list of full occurrences supplies the representative needed for
the comparison tree's geometric witness. -/
theorem Replay.witness [Fintype V] {T : RootedTree V} {cs : List (Cut I)}
    {x y : Active site T.attachment xs a b L R H}
    (hr : Replay x y cs) (done : y.Exhausted)
    {C : V → Prop} {v : I} (hmem : v ∈ xs) (hav : a ≤ v) (hvb : v ≤ b)
    (left : ∃ i, i ≤ a ∧ ¬ C (site i) ∧ x.geom.left a - x.geom.left i = L)
    (right : T.chord (T.owner (site v)) / 2 ≤ R ∨
      ∃ j, b ≤ j ∧ ¬ C (site j) ∧ x.geom.right j - x.geom.left b = R) :
    T.Witness C (site v) y.run :=
  (hr.valid_run done hav hvb left right).witness y.history hmem

/-- For a finite chain it suffices to specify the run, its exterior sites
and their gaps. One exhaustion gives all the witnesses at once. -/
theorem exhaust_with_witnesses [Fintype I] [Fintype V] {T : RootedTree V}
    (x : Active site T.attachment xs a b L R H) (hinj : Function.Injective site)
    {C : V → Prop} (bounds : ∀ v ∈ xs, a ≤ v ∧ v ≤ b)
    (left : ∃ i, i ≤ a ∧ ¬ C (site i) ∧ x.geom.left a - x.geom.left i = L)
    (right : ∀ v ∈ xs, T.chord (T.owner (site v)) / 2 ≤ R ∨
      ∃ j, b ≤ j ∧ ¬ C (site j) ∧ x.geom.right j - x.geom.left b = R) :
    ∃ y cs, Replay x y cs ∧ y.Exhausted ∧ ∀ v ∈ xs, T.Witness C (site v) y.run := by
  obtain ⟨y, cs, hr, done⟩ := x.exhaust_run hinj
  refine ⟨y, cs, hr, done, ?_⟩
  intro v hv
  exact hr.witness done hv (bounds v hv).1 (bounds v hv).2 left (right v hv)


end Active

end OrdinalMST.Shortening
