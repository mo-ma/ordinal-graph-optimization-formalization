import OrdinalMST.General.Runs.RunWindows
import OrdinalMST.General.Runs.Shortening

/-!
# Run operations on comparison-chain coordinates

The occurrence list tracks widths for every site in the run. In contrast
the map p enumerates the retained subsequence used in the area formula.
A shortening uses the clamped list on the old indices to compute the new
window area, while the full list uses the actual updated coordinates.
-/

noncomputable section

namespace OrdinalMST.Shortening

open Window

variable {I V : Type*} [LinearOrder I] [PseudoMetricSpace V]
    {site : I → V} {s : State I} {c : Cut I} {att : V → ℝ}
    {L R E H h : ℝ}

/-- The width at each occurrence in the full run. -/
def State.occurrences (s : State I) (site : I → V) (xs : List I) : List (V × ℝ) :=
  xs.map fun i => (site i, s.width i)

/-- The two formulas for empty-window area agree for ordered intervals. -/
theorem stripArea_eq_window {l r : ℕ → ℝ} {n : ℕ}
    (hl : ∀ i < n, l i ≤ l (i + 1)) (hlr : ∀ i < n, l (i + 1) ≤ r (i + 1)) :
    stripArea l r n = Window.area l r n :=
  (stripArea_eq_sum l r n).trans (Window.area_eq_sum hl hlr).symm

def threshold (site : I → V) (s : State I) (i j : I) : ℝ :=
  max (s.span i j) ((dist (site i) (site j) + min (s.width i) (s.width j) / 2) / (713/1000))

theorem Good.eligible (hs : Good site s) {i j : I} (ht : threshold site s i j ≤ h) :
    dist (site i) (site j) ≤ 713 / 1000 * h := by
  have hw : 0 ≤ min (s.width i) (s.width j) :=
    le_min (sub_nonneg.mpr (hs.ordered i)) (sub_nonneg.mpr (hs.ordered j))
  linarith only [(max_le_iff.mp ht).2, hw]

/-- A legal geometric shortening automatically has an updated height
and energy with the required change in the run potential. -/
theorem Valid.history_step (hc : Valid site s c) (hs : Good site s)
    (hinj : Function.Injective site) (xs : List I)
    (p : ℕ → I) (m n k : ℕ) (ha : p m = c.a) (hb : p (m+n) = c.b)
    (hk : ∀ i ≤ m+n+k, s.kept (p i)) (hp : Monotone p)
    (r : RunHistory att (s.occurrences site xs) L R
      (stripArea (s.left ∘ p) (s.right ∘ p) (m+n+k)) E H h)
    (ht : threshold site s c.a c.b ≤ h) :
    ∃ z E', ∃ t : RunHistory att ((s.shorten c).occurrences site xs) L R
      (stripArea ((s.display c).left ∘ p) ((s.display c).right ∘ p) (m+n+k)) E' H z,
      r.toRun.Shortens t.toRun c.δ := by
  letI : Nonempty I := ⟨c.a⟩
  let inc : V → ℝ := fun v => Cut.contribution (Function.invFun site v) c
  have hi : ∀ v, 0 ≤ inc v ∧ inc v ≤ c.δ :=
    fun v => hc.contribution_bounds (Function.invFun site v)
  have hmap : (s.shorten c).occurrences site xs =
      (s.occurrences site xs).map fun q => (q.1, q.2 + inc q.1) := by
    simp only [State.occurrences, List.map_map, Function.comp_def]
    apply List.map_congr_left
    intro i _
    simp only [inc, hc.width_eq, Function.leftInverse_invFun hinj i]
  rw [hmap]
  exact r.shorten_step inc hc.pos.le (hs.eligible ht) hi
    (hc.display_area_nonneg hs p _ hk hp)
    (hc.run_area_growth hs p m n k ha hb hk hp)

omit [LinearOrder I] [PseudoMetricSpace V] in
/-- The added triangle at a join is already built into the history update. -/
theorem history_join {xs ys : List I} {w E₁ E₂ H₁ H₂ u v : ℝ}
    (l r : ℕ → ℝ) (m n : ℕ)
    (endpoint : r (m+1) = l (m+1)) (step : l (m+1) - l m = w)
    (a : RunHistory att (s.occurrences site xs) L w (stripArea l r m) E₁ H₁ u)
    (b : RunHistory att (s.occurrences site ys) w R
      (stripArea (fun i => l (m+1+i)) (fun i => r (m+1+i)) n) E₂ H₂ v) :
    ∃ z, ∃ t : RunHistory att (s.occurrences site (xs ++ ys)) L R (stripArea l r (m+1+n))
      (E₁ + E₂ + 2 * w ^ 2) (max H₁ H₂) z,
      a.toRun.Joins b.toRun t.toRun := by
  have happ : s.occurrences site (xs ++ ys) =
      s.occurrences site xs ++ s.occurrences site ys := List.map_append
  rw [happ, stripArea_join l r m n w endpoint step]
  exact a.join_step b

/-- The retained subsequence, enumerated from zero. -/
def face (site : I → V) (s : State I) (p : ℕ → I) (n : ℕ) : Window.Face V :=
  ⟨n, site ∘ p, s.left ∘ p, s.right ∘ p⟩

/-- Geometric data at a representative in an exhausted run. The index v
can lie anywhere in the run, including between two retained indices.
D is the chord length used at a missing right end. -/
structure ValidRun (site : I → V) (s : State I) (p : ℕ → I) (n : ℕ)
    (v : I) (L R D h : ℝ) (C : V → Prop) : Prop where
  good : Good site s
  kept : ∀ i ≤ n, s.kept (p i)
  increasing : Monotone p
  first : s.right (p 0) = s.left (p 0)
  last : s.right (p n) = s.left (p n)
  lo : p 0 ≤ v
  hi : v ≤ p n
  left : ∃ u, u ≤ p 0 ∧ ¬ C (site u) ∧ s.left (p 0) - s.left u = L
  right : D / 2 ≤ R ∨ ∃ u, p n ≤ u ∧ ¬ C (site u) ∧ s.right u - s.left (p n) = R
  exhausted : ∀ i j, i < j → j ≤ n →
    dist (site (p i)) (site (p j)) < s.gap (p i) (p j) →
    h < threshold site s (p i) (p j)

variable {p : ℕ → I} {n : ℕ} {v : I} {D : ℝ} {C : V → Prop}

theorem ValidRun.ordered (r : ValidRun site s p n v L R D h C) :
    Ordered (face site s p n) := by
  refine ⟨r.first, r.last, fun i _ => r.good.ordered (p i), ?_, ?_, ?_⟩
  · exact fun i j hij hj =>
      r.good.left_mono (r.kept i (hij.trans hj)) (r.kept j hj) (r.increasing hij)
  · exact fun i j hij hj =>
      r.good.right_mono (r.kept i (hij.trans hj)) (r.kept j hj) (r.increasing hij)
  · exact fun _ _ hij _ => r.good.outer (r.increasing hij)

theorem ValidRun.placed (r : ValidRun site s p n v L R D h C) :
    Placed (face site s p n) (site v) (s.left v) (s.right v) := by
  refine ⟨r.good.ordered v, ?_, ?_, ?_⟩
  · rw [dist_comm]
    exact r.good.outer r.lo
  · change dist (site v) (site (p n)) ≤ s.left (p n) - s.left v
    rw [← r.last]
    exact r.good.outer r.hi
  · intro i _
    rcases le_total (p i) v with hle | hge
    · exact Or.inl (r.good.outer hle)
    · right
      rw [dist_comm]
      exact r.good.outer hge

theorem ValidRun.exterior_left (r : ValidRun site s p n v L R D h C) :
    ∃ u, Exterior (face site s p n) C (site v) (s.right v) L u := by
  obtain ⟨u, hu, hout, hgap⟩ := r.left
  refine ⟨site u, hout, ?_, ?_⟩
  · intro i _
    have hspan := r.good.outer (hu.trans (r.increasing (Nat.zero_le i)))
    unfold State.span at hspan
    simp only [face, Function.comp_apply]
    linarith only [hspan, hgap]
  · have hspan := r.good.outer (hu.trans r.lo)
    unfold State.span at hspan
    simp only [face, Function.comp_apply]
    linarith only [hspan, hgap]

theorem ValidRun.exterior_right (r : ValidRun site s p n v L R D h C) :
    D / 2 ≤ R ∨ ∃ u, Exterior (face site s p n).rev C (site v) (-s.left v) R u := by
  rcases r.right with hl | ⟨u, hu, hout, hgap⟩
  · exact Or.inl hl
  right
  refine ⟨site u, hout, ?_, ?_⟩
  · intro i _
    have hspan := r.good.outer ((r.increasing (Nat.sub_le n i)).trans hu)
    unfold State.span at hspan
    simp only [face, Face.rev, Function.comp_apply, Nat.sub_zero, r.last]
    rw [dist_comm]
    linarith only [hspan, hgap]
  · have hspan := r.good.outer (r.hi.trans hu)
    unfold State.span at hspan
    simp only [face, Face.rev, Function.comp_apply, Nat.sub_zero, r.last]
    rw [dist_comm]
    linarith only [hspan, hgap]

theorem ValidRun.area_eq (r : ValidRun site s p n v L R D h C) :
    stripArea (s.left ∘ p) (s.right ∘ p) n = Window.area (s.left ∘ p) (s.right ∘ p) n :=
  stripArea_eq_window (fun i hi => r.ordered.left i (i+1) (Nat.le_succ i) hi)
    (fun i hi => r.ordered.valid (i+1) hi)

/-- The finite set of strict violations provides all the thresholds
needed to use the deferred area lemma on the retained sequence. -/
theorem ValidRun.windows (r : ValidRun site s p n v L R D h C) :
    ∃ cuts : Finset ℝ, (∀ X ∈ cuts, h < X) ∧ Ordered (face site s p n) ∧
      Placed (face site s p n) (site v) (s.left v) (s.right v) ∧
      (∃ u, Exterior (face site s p n) C (site v) (s.right v) L u) ∧
      (D / 2 ≤ R ∨ ∃ u, Exterior (face site s p n).rev C (site v) (-s.left v) R u) ∧
      stripArea (s.left ∘ p) (s.right ∘ p) n = Window.area (s.left ∘ p) (s.right ∘ p) n ∧
      Registered (face site s p n) cuts := by
  classical
  let pairs := ((Finset.range (n+1)).product (Finset.range (n+1))).filter fun t =>
    t.1 < t.2 ∧ dist (site (p t.1)) (site (p t.2)) < s.gap (p t.1) (p t.2)
  let cuts := pairs.image fun t => threshold site s (p t.1) (p t.2)
  refine ⟨cuts, ?_, r.ordered, r.placed, r.exterior_left, r.exterior_right, r.area_eq, ?_⟩
  · intro X hx
    obtain ⟨⟨i, j⟩, hij, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hm, hlt, hd⟩ := Finset.mem_filter.mp hij
    have hj : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hm).2)
    exact r.exhausted i j hlt hj hd
  · intro i j hij hj hd
    change j ≤ n at hj
    have hi : i ≤ n := hij.le.trans hj
    exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_range.mpr (Nat.lt_succ_of_le hj)⟩,
      hij, hd⟩, rfl⟩

end OrdinalMST.Shortening
