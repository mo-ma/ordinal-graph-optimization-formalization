import OrdinalMST.General.Runs.RunExhaustion

/-!
# Initializing and joining live runs

An occurrence on its own has zero width, area and energy. At a join,
the occurrence lists concatenate, the retained indices concatenate,
and the comparison edge separating the two old runs is used once.
-/

noncomputable section

namespace OrdinalMST.Shortening.Active

variable {I V : Type*} [LinearOrder I] [PseudoMetricSpace V]
    {site : I → V} {s : State I}

/-- Lift the initial numerical run to the singleton geometric history at
an unshortened site of a comparison chain. -/
def singleton [Fintype V] (T : RootedTree V) (v : I)
    (hg : Good site s) (hk : s.kept v) (hw : s.width v = 0) :
    Active site T.attachment [v] v v (T.weight (site v)) (T.right (site v))
      (T.attachment (site v)) where
  geom := s
  n := 0
  p := fun _ => v
  E := 0
  h := (T.single (site v)).h
  good := hg
  kept := fun _ _ => hk
  increasing := monotone_const
  beginAt := rfl
  endAt := rfl
  first := hw
  last := hw
  history := by
    have ht := (T.single (site v)).ht
    change IsHeight (T.weight (site v)) (T.right (site v))
      (0 + (118 / 100) ^ 2 * T.attachment (site v) ^ 2) (T.single (site v)).h at ht
    rw [zero_add] at ht
    simp only [State.occurrences, List.map_cons, List.map_nil, hw,
      stripArea_eq_sum, Finset.range_zero, Finset.sum_empty]
    exact .start _ (T.single (site v)).left (T.single (site v)).right
      (T.attachment_nonneg _) ht

@[simp] theorem singleton_run [Fintype V] (T : RootedTree V) (v : I)
    (hg : Good site s) (hk : s.kept v) (hw : s.width v = 0) :
    (singleton T v hg hk hw).run = T.single (site v) := rfl

variable {att : V → ℝ} {xs ys : List I} {a b c d : I} {L R w H K : ℝ}

private def stitch (p : ℕ → I) (n : ℕ) (q : ℕ → I) (i : ℕ) : I :=
  if i ≤ n then p i else q (i - (n + 1))

omit [LinearOrder I] in
private theorem stitch_left (p : ℕ → I) (n : ℕ) (q : ℕ → I) {i : ℕ} (hi : i ≤ n) :
    stitch p n q i = p i := if_pos hi

omit [LinearOrder I] in
private theorem stitch_right (p : ℕ → I) (n : ℕ) (q : ℕ → I) (i : ℕ) :
    stitch p n q (n + 1 + i) = q i := by
  rw [stitch, if_neg (by omega), Nat.add_sub_cancel_left]

private theorem stitch_mono {p q : ℕ → I} (n : ℕ) (hp : Monotone p) (hq : Monotone q)
    (hgap : p n ≤ q 0) : Monotone (stitch p n q) := by
  intro i j hij
  rw [stitch, stitch]
  by_cases hj : j ≤ n
  · rw [if_pos hj, if_pos (hij.trans hj)]
    exact hp hij
  · rw [if_neg hj]
    split
    next hi => exact (hp hi).trans (hgap.trans (hq (Nat.zero_le _)))
    next => exact hq (Nat.sub_le_sub_right hij _)

/-- A common geometry and a singleton gap of the shared end weight suffice
to construct the joined history and its potential update. -/
theorem join (x : Active site att xs a b L w H)
    (y : Active site att ys c d w R K)
    (same : x.geom = y.geom) (sep : b ≤ c)
    (gap : x.geom.left c - x.geom.left b = w) :
    ∃ z : Active site att (xs ++ ys) a d L R (max H K),
      z.geom = x.geom ∧ x.run.Joins y.run z.run := by
  let p := stitch x.p x.n y.p
  let l := x.geom.left ∘ p
  let r := x.geom.right ∘ p
  have hl (i : ℕ) (hi : i ≤ x.n) : p i = x.p i := stitch_left _ _ _ hi
  have hr (i : ℕ) : p (x.n + 1 + i) = y.p i := stitch_right _ _ _ _
  have hmid : p (x.n + 1) = c := (hr 0).trans y.beginAt
  have hgap : l (x.n + 1) - l x.n = w := by
    simp only [l, Function.comp_apply, hmid, hl _ le_rfl, x.endAt, gap]
  have he : r (x.n + 1) = l (x.n + 1) := by
    simp only [r, l, Function.comp_apply, hmid, same]
    exact sub_eq_zero.mp y.first
  have hA : stripArea l r (x.n + 1 + y.n) =
      stripArea (x.geom.left ∘ x.p) (x.geom.right ∘ x.p) x.n +
      stripArea (y.geom.left ∘ y.p) (y.geom.right ∘ y.p) y.n + w ^ 2 / 2 := by
    rw [stripArea_join l r x.n y.n w he hgap]
    have h₁ : stripArea l r x.n =
        stripArea (x.geom.left ∘ x.p) (x.geom.right ∘ x.p) x.n := by
      apply stripArea_congr
      intro i hi
      simp only [l, r, Function.comp_apply, hl i hi, and_self]
    have h₂ : stripArea (fun i => l (x.n+1+i)) (fun i => r (x.n+1+i)) y.n =
        stripArea (y.geom.left ∘ y.p) (y.geom.right ∘ y.p) y.n := by
      apply stripArea_congr
      intro i _
      simp only [l, r, Function.comp_apply, hr i, same, and_self]
    rw [h₁, h₂]
  have hoc : x.geom.occurrences site (xs ++ ys) =
      x.geom.occurrences site xs ++ y.geom.occurrences site ys := by
    rw [same]
    exact List.map_append
  obtain ⟨u, hist, hj⟩ := x.history.join_step y.history
  have hh : RunHistory att (x.geom.occurrences site (xs ++ ys)) L R
      (stripArea l r (x.n + 1 + y.n)) (x.E + y.E + 2 * w ^ 2) (max H K) u := by
    rw [hA, hoc]
    exact hist
  have hk : ∀ i ≤ x.n + 1 + y.n, x.geom.kept (p i) := by
    intro i hi
    by_cases hle : i ≤ x.n
    · rw [hl i hle]
      exact x.kept _ hle
    · change x.geom.kept (stitch x.p x.n y.p i)
      rw [stitch, if_neg hle, same]
      exact y.kept _ (by omega)
  let z : Active site att (xs ++ ys) a d L R (max H K) := {
    geom := x.geom
    n := x.n + 1 + y.n
    p := p
    E := x.E + y.E + 2 * w ^ 2
    h := u
    good := x.good
    kept := hk
    increasing := stitch_mono x.n x.increasing y.increasing
      (x.endAt.le.trans (sep.trans y.beginAt.ge))
    beginAt := (hl 0 (Nat.zero_le _)).trans x.beginAt
    endAt := (hr y.n).trans y.endAt
    first := x.first
    last := by rw [same]; exact y.last
    history := hh }
  exact ⟨z, rfl, hj⟩

/-- A matching local flow for pieces whose spans add at the common endpoint. -/
theorem join_flow (x : Active site att xs a b L w H)
    (y : Active site att ys c d w R K)
    (z : Active site att (xs ++ ys) a d L R (max H K))
    (sep : b ≤ c) (i : I) (hi : i ≤ a) (top : V) (bottom : Bool)
    (spans : z.geom.span i d = x.geom.span i b + y.geom.span b d)
    (rest : List (Piece V)) :
    Flow (x.piece i hi top false :: y.piece b sep top bottom :: rest)
      (z.piece i hi top bottom :: rest) 0 0 := by
  have he : z.piece i hi top bottom =
      (x.piece i hi top false).join (y.piece b sep top bottom) rfl := by
    unfold piece Piece.join
    congr 1
  rw [he]
  exact .join rfl rfl rfl

/-- The full list belongs to the same interval of the chain as the
retained indices. -/
def InRange (xs : List I) (a b : I) : Prop := ∀ i ∈ xs, a ≤ i ∧ i ≤ b

/-- Replacing the coordinates outside this run and translating every
occurrence inside it leaves both the history and the projected run intact. -/
theorem translate (x : Active site att xs a b L R H) (in_x : InRange xs a b)
    (hg : Good site s) (δ : ℝ)
    (he : ∀ i, a ≤ i → i ≤ b → s.left i = x.geom.left i - δ ∧ s.right i = x.geom.right i - δ)
    (hk : ∀ i, a ≤ i → i ≤ b → x.geom.kept i → s.kept i) :
    ∃ z : Active site att xs a b L R H, z.geom = s ∧ z.run = x.run := by
  have hw (i : I) (ha : a ≤ i) (hb : i ≤ b) : s.width i = x.geom.width i := by
    unfold State.width
    rw [(he i ha hb).1, (he i ha hb).2]
    ring
  have hm : s.occurrences site xs = x.geom.occurrences site xs := by
    unfold State.occurrences
    apply List.map_congr_left
    intro i hi
    rw [hw i (in_x i hi).1 (in_x i hi).2]
  have hlo (i : ℕ) : a ≤ x.p i := x.beginAt.ge.trans (x.increasing (Nat.zero_le i))
  have hhi (i : ℕ) (hi : i ≤ x.n) : x.p i ≤ b := (x.increasing hi).trans_eq x.endAt
  have ha : stripArea (s.left ∘ x.p) (s.right ∘ x.p) x.n =
      stripArea (x.geom.left ∘ x.p) (x.geom.right ∘ x.p) x.n :=
    stripArea_shift δ (fun i hi => he (x.p i) (hlo i) (hhi i hi))
  let z : Active site att xs a b L R H := {
    geom := s
    n := x.n
    p := x.p
    E := x.E
    h := x.h
    good := hg
    kept := fun i hi => hk (x.p i) (hlo i) (hhi i hi) (x.kept i hi)
    increasing := x.increasing
    beginAt := x.beginAt
    endAt := x.endAt
    first := (hw _ le_rfl x.ordered).trans x.first
    last := (hw _ x.ordered le_rfl).trans x.last
    history := by rw [hm, ha]; exact x.history }
  exact ⟨z, rfl, rfl⟩

/-- Use the first geometry through b and the second one strictly after b,
with the right side translated by δ. -/
def splice (b : I) (s t : State I) (δ : ℝ) : State I where
  left i := if i ≤ b then s.left i else t.left i - δ
  right i := if i ≤ b then s.right i else t.right i - δ
  kept i := if i ≤ b then s.kept i else t.kept i

/-- All cross distances are covered by the metric path through the two
bordering singletons. This allows the two input runs to have independent
earlier shortenings on the same comparison chain. -/
theorem splice_good (x : Active site att xs a b L w H)
    (y : Active site att ys c d w R K)
    (next : ∀ j, b < j → c ≤ j)
    (hw : dist (site b) (site c) = w)
    {δ : ℝ} (hs : y.geom.left c - δ = x.geom.left b + w) :
    Good site (splice b x.geom y.geom δ) := by
  have hb : x.geom.right b = x.geom.left b := sub_eq_zero.mp x.last
  have hc : y.geom.right c = y.geom.left c := sub_eq_zero.mp y.first
  have kb : x.geom.kept b := (congrArg x.geom.kept x.endAt).mp (x.kept x.n le_rfl)
  have kc : y.geom.kept c := (congrArg y.geom.kept y.beginAt).mp (y.kept 0 (Nat.zero_le _))
  have hn : 0 ≤ w := hw ▸ dist_nonneg
  constructor
  · intro i j hij
    by_cases hj : j ≤ b
    · simp only [State.span, splice, if_pos hj, if_pos (hij.trans hj)]
      exact x.good.outer hij
    · by_cases hi : i ≤ b
      · have h₁ := x.good.outer hi
        have h₂ := y.good.outer (next j (not_le.mp hj))
        unfold State.span at h₁ h₂
        simp only [State.span, splice, if_neg hj, if_pos hi]
        linarith only [h₁, h₂, hs, hb, hw, dist_triangle (site i) (site b) (site j),
          dist_triangle (site b) (site c) (site j)]
      · have h := y.good.outer hij
        unfold State.span at h
        simp only [State.span, splice, if_neg hi, if_neg hj]
        linarith only [h]
  · intro i j ki kj hij
    by_cases hj : j ≤ b
    · simp only [splice, if_pos hj, if_pos (hij.trans hj)] at ki kj ⊢
      exact x.good.left_mono ki kj hij
    · by_cases hi : i ≤ b
      · simp only [splice, if_neg hj, if_pos hi] at ki kj ⊢
        linarith only [x.good.left_mono ki kb hi, y.good.left_mono kc kj (next j (not_le.mp hj)),
          hs, hn]
      · simp only [splice, if_neg hj, if_neg hi] at ki kj ⊢
        exact sub_le_sub_right (y.good.left_mono ki kj hij) _
  · intro i j ki kj hij
    by_cases hj : j ≤ b
    · simp only [splice, if_pos hj, if_pos (hij.trans hj)] at ki kj ⊢
      exact x.good.right_mono ki kj hij
    · by_cases hi : i ≤ b
      · simp only [splice, if_neg hj, if_pos hi] at ki kj ⊢
        linarith only [x.good.right_mono ki kb hi, y.good.right_mono kc kj (next j (not_le.mp hj)),
          hs, hn, hb, hc]
      · simp only [splice, if_neg hj, if_neg hi] at ki kj ⊢
        exact sub_le_sub_right (y.good.right_mono ki kj hij) _

/-- A complete join preserves the outside gaps, adds the two spans
measured from a common predecessor, and is a legitimate potential step. -/
structure Joined (x : Active site att xs a b L w H)
    (y : Active site att ys c d w R K)
    (z : Active site att (xs ++ ys) a d L R (max H K)) : Prop where
  update : x.run.Joins y.run z.run
  left : ∀ i ≤ a, z.geom.left i = x.geom.left i
  right : ∀ j, d ≤ j →
    z.geom.right j - z.geom.left d = y.geom.right j - y.geom.left d
  spans : ∀ i ≤ a, z.geom.span i d = x.geom.span i b + y.geom.span b d

/-- Concatenate independently maintained runs that touch at a common edge.
No synchronization of coordinates outside the two runs is needed. -/
theorem join_independent (x : Active site att xs a b L w H)
    (y : Active site att ys c d w R K)
    (in_x : InRange xs a b) (in_y : InRange ys c d)
    (sep : b < c) (next : ∀ j, b < j → c ≤ j)
    (hw : dist (site b) (site c) = w) (edge : y.geom.left c - y.geom.left b = w) :
    ∃ z, Joined x y z := by
  let δ := y.geom.left b - x.geom.left b
  let g := splice b x.geom y.geom δ
  have hs : y.geom.left c - δ = x.geom.left b + w := by
    unfold δ
    linarith only [edge]
  have hg : Good site g := splice_good x y next hw hs
  obtain ⟨u, hu, hur⟩ := x.translate in_x hg 0
    (by intro i _ hi; simp only [g, splice, if_pos hi, sub_zero, and_self])
    (by intro i _ hi; simp only [g, splice, if_pos hi, imp_self])
  obtain ⟨v, hv, hvr⟩ := y.translate in_y hg δ
    (by intro i hi _; simp only [g, splice, if_neg (not_le.mpr (sep.trans_le hi)), and_self])
    (by intro i hi _; simp only [g, splice, if_neg (not_le.mpr (sep.trans_le hi)), imp_self])
  have hgap : u.geom.left c - u.geom.left b = w := by
    rw [hu]
    simp only [g, splice, if_neg (not_le.mpr sep), if_pos le_rfl]
    linarith only [hs]
  obtain ⟨z, hz, hj⟩ := u.join v (hu.trans hv.symm) sep.le hgap
  rw [hur, hvr] at hj
  have he := hz.trans hu
  have hd : b < d := sep.trans_le y.ordered
  refine ⟨z, hj, ?_, ?_, ?_⟩
  · intro i hi
    rw [he]
    exact if_pos (hi.trans x.ordered)
  · intro j hj'
    rw [he]
    simp only [g, splice, if_neg (not_le.mpr hd), if_neg (not_le.mpr (hd.trans_le hj'))]
    ring
  · intro i hi
    rw [he]
    simp only [g, splice, State.span, if_neg (not_le.mpr hd), if_pos (hi.trans x.ordered), δ]
    linarith only [sub_eq_zero.mp x.last]

/-- One complete local update. Two old runs contribute their histories,
their boundary geometry, and their lists of sites. The new run supplies
a witness for every site and realizes both the forest and piece updates
with equal shortening totals. -/
theorem join_exhaust [Fintype I] [Fintype V] {T : RootedTree V}
    (x : Active site T.attachment xs a b L w H)
    (y : Active site T.attachment ys c d w R K)
    (hinj : Function.Injective site)
    (in_x : InRange xs a b) (in_y : InRange ys c d)
    (sep : b < c) (next : ∀ j, b < j → c ≤ j)
    (hw : dist (site b) (site c) = w) (edge : y.geom.left c - y.geom.left b = w)
    {C : V → Prop}
    (left : ∃ i, i ≤ a ∧ ¬ C (site i) ∧ x.geom.left a - x.geom.left i = L)
    (right : ∀ v ∈ xs ++ ys, T.chord (T.owner (site v)) / 2 ≤ R ∨
      ∃ j, d ≤ j ∧ ¬ C (site j) ∧ y.geom.right j - y.geom.left d = R) :
    ∃ (z : Active site T.attachment (xs ++ ys) a d L R (max H K)) (cs : List (Cut I)),
      z.Exhausted ∧ (∀ v ∈ xs ++ ys, T.Witness C (site v) z.run) ∧
      (∀ (rank : V → V → ℕ) (P : V → V → List Run → Prop)
          (rooted : Bool) (us : List Run) (ds : Forest),
        OrdinalMST.Trace rank P (⟨rooted, x.run :: y.run :: us⟩ :: ds)
          (⟨rooted, z.run :: us⟩ :: ds) [] (cs.map Cut.δ).sum 0) ∧
      ∀ (i : I) (hi : i ≤ a) (top : V) (bottom : Bool) (rest : List (Piece V)),
        Flow (x.piece i hi top false :: y.piece b sep.le top bottom :: rest)
          (z.piece i hi top bottom :: rest) (cs.map Cut.δ).sum 0 := by
  obtain ⟨u, hu⟩ := join_independent x y in_x in_y sep next hw edge
  have hbounds : InRange (xs ++ ys) a d := by
    intro v hv
    rcases List.mem_append.mp hv with hx | hy
    · exact ⟨(in_x v hx).1, (in_x v hx).2.trans (sep.le.trans y.ordered)⟩
    · exact ⟨x.ordered.trans (sep.le.trans (in_y v hy).1), (in_y v hy).2⟩
  have hleft : ∃ i, i ≤ a ∧ ¬ C (site i) ∧ u.geom.left a - u.geom.left i = L := by
    obtain ⟨i, hi, hout, hgap⟩ := left
    refine ⟨i, hi, hout, ?_⟩
    rw [hu.left a le_rfl, hu.left i hi, hgap]
  have hright : ∀ v ∈ xs ++ ys, T.chord (T.owner (site v)) / 2 ≤ R ∨
      ∃ j, d ≤ j ∧ ¬ C (site j) ∧ u.geom.right j - u.geom.left d = R := by
    intro v hv
    rcases right v hv with hlong | ⟨j, hj, hout, hgap⟩
    · exact Or.inl hlong
    · exact Or.inr ⟨j, hj, hout, (hu.right j hj).trans hgap⟩
  obtain ⟨z, cs, replay, done, all⟩ := u.exhaust_with_witnesses hinj hbounds hleft hright
  refine ⟨z, cs, done, all, ?_, ?_⟩
  · intro rank P rooted us ds
    have tr : OrdinalMST.Trace rank P (⟨rooted, x.run :: y.run :: us⟩ :: ds)
        (⟨rooted, u.run :: us⟩ :: ds) [] 0 0 := .join hu.update
    simpa only [List.append_nil, zero_add] using tr.seq (replay.potential rank P rooted us ds)
  · intro i hi top bottom rest
    have fl := join_flow x y u sep.le i hi top bottom (hu.spans i hi) rest
    simpa only [zero_add] using fl.seq (replay.flow i hi top bottom rest)


end OrdinalMST.Shortening.Active
