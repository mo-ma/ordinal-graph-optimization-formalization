import OrdinalMST.General.Potential.Height

/-!
# The energy and width invariants along a run history

Each entry of the list is an occurrence and its current width. A geometric
shortening supplies the change in empty-window area and a width increment
between zero and the shortening size for each occurrence. The history keeps
all the entries, including those removed from the geometric search.
-/

noncomputable section

namespace OrdinalMST

variable {I : Type*}

/-- A live run with occurrence list, boundary weights, empty-window area,
energy, maximal attachment, and height, in this order. -/
inductive RunHistory (att : I → ℝ) :
    List (I × ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop where
  | start (i : I) {L R h : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (ha : 0 ≤ att i)
      (hh : IsHeight L R ((118 / 100) ^ 2 * att i ^ 2) h) :
      RunHistory att [(i, 0)] L R 0 0 (att i) h
  | shorten {xs L R A E H h} (prev : RunHistory att xs L R A E H h)
      {δ k A' E' z : ℝ} (inc : I → ℝ) (hδ : 0 ≤ δ) (hk : k ≤ 713 / 1000 * h)
      (hi : ∀ i, 0 ≤ inc i ∧ inc i ≤ δ) (ha : 0 ≤ A') (hg : A' ≤ A + k * δ + δ ^ 2 / 2)
      (hy : Y L R z = Y L R h + 1426 / 1000 * δ)
      (hz : IsHeight L R (E' + (118 / 100) ^ 2 * H ^ 2) z) :
      RunHistory att (xs.map fun p => (p.1, p.2 + inc p.1)) L R A' E' H z
  | join {xs ys L w R A₁ A₂ E₁ E₂ H₁ H₂ p q z}
      (left : RunHistory att xs L w A₁ E₁ H₁ p)
      (right : RunHistory att ys w R A₂ E₂ H₂ q)
      (hz : IsHeight L R (E₁ + E₂ + 2 * w ^ 2 + (118 / 100) ^ 2 * (max H₁ H₂) ^ 2) z) :
      RunHistory att (xs ++ ys) L R (A₁ + A₂ + w ^ 2 / 2) (E₁ + E₂ + 2 * w ^ 2)
        (max H₁ H₂) z

/-- The area and occurrence estimates include positivity, attainment of
the attachment maximum, and the exact maximal-height equation. -/
structure RunInvariant (att : I → ℝ) (xs : List (I × ℝ)) (L R A E H h : ℝ) : Prop where
  left : 0 ≤ L
  right : 0 ≤ R
  area : 0 ≤ A
  energy : 4 * A ≤ E
  attachment : 0 ≤ H
  height : IsHeight L R (E + (118 / 100) ^ 2 * H ^ 2) h
  peak : ∃ i w, (i, w) ∈ xs ∧ att i = H
  each : ∀ i w, (i, w) ∈ xs →
    0 ≤ w ∧ 0 ≤ att i ∧ att i ≤ H ∧ 118 / 100 * att i + 1426 / 1000 * w ≤ h

variable {att : I → ℝ} {xs ys : List (I × ℝ)} {L R A E H h : ℝ}

theorem RunInvariant.energy_nonneg (r : RunInvariant att xs L R A E H h) : 0 ≤ E := by
  linarith only [r.area, r.energy]

private theorem RunInvariant.start (i : I) (hL : 0 ≤ L) (hR : 0 ≤ R) (ha : 0 ≤ att i)
    (hh : IsHeight L R ((118 / 100) ^ 2 * att i ^ 2) h) :
    RunInvariant att [(i, 0)] L R 0 0 (att i) h := by
  refine ⟨hL, hR, le_rfl, by norm_num, ha, by rw [zero_add]; exact hh,
    ⟨i, 0, by simp, rfl⟩, ?_⟩
  intro j w hj
  obtain ⟨hj, hw⟩ := Prod.mk.inj (List.mem_singleton.mp hj)
  subst j w
  exact ⟨le_rfl, ha, le_rfl, by simpa using (hh.singleton hL hR ha).1⟩

private theorem RunInvariant.shorten (r : RunInvariant att xs L R A E H h)
    {δ k A' E' z : ℝ} (inc : I → ℝ) (hδ : 0 ≤ δ) (hk : k ≤ 713 / 1000 * h)
    (hi : ∀ i, 0 ≤ inc i ∧ inc i ≤ δ) (ha : 0 ≤ A') (hg : A' ≤ A + k * δ + δ ^ 2 / 2)
    (hy : Y L R z = Y L R h + 1426 / 1000 * δ)
    (hz : IsHeight L R (E' + (118 / 100) ^ 2 * H ^ 2) z) :
    RunInvariant att (xs.map fun p => (p.1, p.2 + inc p.1)) L R A' E' H z := by
  obtain ⟨u, V, hu, hy', _, he, hwidth⟩ := r.height.shorten hδ hk r.energy hg
  obtain ⟨huz, hv⟩ := hu.of_Y_eq hz (hy'.trans hy.symm)
  subst u
  refine ⟨r.left, r.right, ha, by linarith only [he, hv], r.attachment, hz, ?_, ?_⟩
  · obtain ⟨i, w, hmem, hp⟩ := r.peak
    exact ⟨i, w + inc i, List.mem_map.mpr ⟨(i, w), hmem, rfl⟩, hp⟩
  · intro j t hmem
    obtain ⟨⟨i, w⟩, hiw, heq⟩ := List.mem_map.mp hmem
    have hp : (i, w + inc i) = (j, t) := heq
    obtain ⟨hj, ht⟩ := Prod.mk.inj hp
    subst j t
    obtain ⟨hw, ha', hle, hbud⟩ := r.each i w hiw
    exact ⟨add_nonneg hw (hi i).1, ha', hle,
      hwidth _ _ _ hbud (add_le_add_left (hi i).2 w)⟩

private theorem RunInvariant.join {w A₁ A₂ E₁ E₂ H₁ H₂ p q z : ℝ}
    (r : RunInvariant att xs L w A₁ E₁ H₁ p)
    (s : RunInvariant att ys w R A₂ E₂ H₂ q)
    (hz : IsHeight L R (E₁ + E₂ + 2 * w ^ 2 + (118 / 100) ^ 2 * (max H₁ H₂) ^ 2) z) :
    RunInvariant att (xs ++ ys) L R (A₁ + A₂ + w ^ 2 / 2) (E₁ + E₂ + 2 * w ^ 2)
      (max H₁ H₂) z := by
  obtain ⟨hp, hq, he⟩ := concat_budgets r.right r.attachment s.attachment
    r.energy_nonneg s.energy_nonneg r.height s.height hz r.energy s.energy
  refine ⟨r.left, s.right, by linarith only [r.area, s.area, sq_nonneg w], he,
    r.attachment.trans (le_max_left _ _), hz, ?_, ?_⟩
  · rcases le_total H₁ H₂ with hle | hge
    · obtain ⟨i, a, hi, ha⟩ := s.peak
      exact ⟨i, a, List.mem_append.mpr (Or.inr hi), ha.trans (max_eq_right hle).symm⟩
    · obtain ⟨i, a, hi, ha⟩ := r.peak
      exact ⟨i, a, List.mem_append.mpr (Or.inl hi), ha.trans (max_eq_left hge).symm⟩
  · intro i a hi
    rcases List.mem_append.mp hi with hr | hs
    · obtain ⟨ha, ha', hle, hbud⟩ := r.each i a hr
      exact ⟨ha, ha', hle.trans (le_max_left _ _), hbud.trans hp⟩
    · obtain ⟨ha, ha', hle, hbud⟩ := s.each i a hs
      exact ⟨ha, ha', hle.trans (le_max_right _ _), hbud.trans hq⟩

/-- The refined energy and local height bounds hold at any depth in the
history of a live run, with no restriction on the order of its updates. -/
theorem RunHistory.invariant (r : RunHistory att xs L R A E H h) :
    RunInvariant att xs L R A E H h := by
  induction r with
  | start i hL hR ha hh => exact RunInvariant.start i hL hR ha hh
  | shorten _ inc hδ hk hi ha hg hy hz ih => exact ih.shorten inc hδ hk hi ha hg hy hz
  | join _ _ hz ih₁ ih₂ => exact ih₁.join ih₂ hz

/-- A starting height exists for every choice of nonnegative endpoint and
attachment weights. -/
theorem RunHistory.initial (i : I) (hL : 0 ≤ L) (hR : 0 ≤ R) (ha : 0 ≤ att i) :
    ∃ t, RunHistory att [(i, 0)] L R 0 0 (att i) t := by
  obtain ⟨t, ht⟩ := exists_height hL hR
    (show 0 ≤ (118 / 100 : ℝ) ^ 2 * att i ^ 2 by linarith only [sq_nonneg (att i)])
  exact ⟨t, .start i hL hR ha ht⟩

/-- There is no feasibility condition on the new energy to check after
a geometric shortening that satisfies the stated area bound. -/
theorem RunHistory.can_shorten (r : RunHistory att xs L R A E H h)
    {δ k A' : ℝ} (inc : I → ℝ) (hδ : 0 ≤ δ) (hk : k ≤ 713 / 1000 * h)
    (hi : ∀ i, 0 ≤ inc i ∧ inc i ≤ δ) (ha : 0 ≤ A') (hg : A' ≤ A + k * δ + δ ^ 2 / 2) :
    ∃ z E', RunHistory att (xs.map fun p => (p.1, p.2 + inc p.1)) L R A' E' H z ∧
      Y L R z = Y L R h + 1426 / 1000 * δ := by
  have hr := r.invariant
  obtain ⟨u, V, hu, hy, _⟩ := hr.height.shorten hδ hk hr.energy hg
  exact ⟨u, V, r.shorten inc hδ hk hi ha hg hy hu, hy⟩

theorem RunHistory.can_join {w A₁ A₂ E₁ E₂ H₁ H₂ p q : ℝ}
    (r : RunHistory att xs L w A₁ E₁ H₁ p)
    (s : RunHistory att ys w R A₂ E₂ H₂ q) :
    ∃ z, RunHistory att (xs ++ ys) L R (A₁ + A₂ + w ^ 2 / 2) (E₁ + E₂ + 2 * w ^ 2)
      (max H₁ H₂) z := by
  have hr := r.invariant
  have hs := s.invariant
  have hU : 0 ≤ E₁ + E₂ + 2 * w ^ 2 + (118 / 100) ^ 2 * (max H₁ H₂) ^ 2 := by
    linarith only [hr.energy_nonneg, hs.energy_nonneg, sq_nonneg w, sq_nonneg (max H₁ H₂)]
  obtain ⟨z, hz⟩ := exists_height hr.left hs.right hU
  exact ⟨z, .join r s hz⟩

end OrdinalMST
