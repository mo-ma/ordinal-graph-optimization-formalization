import OrdinalMST.General.Windows.TwoArms
import OrdinalMST.General.Windows.Rows

/-!
# The deferred one-arm envelope

We work in the normalization with threshold one and anchor zero. The
exterior singleton has coordinate o. The admissible positions for a cut
are defined by testing the initial threshold and all eligible raised
values against the same predicate. This avoids choosing maximizers and
also describes the right-hand boundary at zero using a closed cut.
-/

noncomputable section
namespace OrdinalMST.Window

variable {V : Type*} [PseudoMetricSpace V]

/-- Data of the normalized arm. Only intervals strictly to the left of
the cutoff 1/2 enter the envelope. -/
structure Arm (V : Type*) [PseudoMetricSpace V] extends Face V where
  o : ℝ
  ext : V
  c : V → ℝ
  ord : Ordered toFace
  pairs : PairCondition toFace 1
  start : o ≤ l 0
  anchor : o ≤ 0
  outside : ∀ i ≤ n, dist ext (site i) ≤ r i - o
  upper : ∀ i, c i ≤ dist i ext
  nn : ∀ i, 0 ≤ c i
  capped : ∀ i, c i ≤ 1
  prop : ∀ i j, c j < dist i j → c i ≤ dist i j
  positive : ∀ i ≤ n, 0 < l i → r i < 1/2 → 1 ≤ r i + c (site i)

/-- Capping the labels preserves the normalized arm hypotheses. -/
def Arm.of_normalized (F : Face V) (u : V) (L : ℝ) (b : V → ℝ)
    (hL : 0 ≤ L) (ord : Ordered F)
    (ext : ∀ i ≤ F.n, dist u (F.site i) ≤ F.r i - (F.l 0 - L))
    (pairs : PairCondition F 1) (nn : ∀ i, 0 ≤ b i) (up : ∀ i, b i ≤ dist i u)
    (prop : ∀ i j, b j < dist i j → b i ≤ dist i j) (start : F.l 0 - L ≤ 0)
    (pos : ∀ i ≤ F.n, 0 < F.l i → F.r i < 1/2 → 1 ≤ F.r i + b (F.site i)) :
    Arm V where
  toFace := F
  o := F.l 0 - L
  ext := u
  c := fun i => min (b i) 1
  ord := ord
  pairs := pairs
  start := by linarith
  anchor := start
  outside := ext
  upper := fun i => (min_le_left _ _).trans (up i)
  nn := fun i => le_min (nn i) zero_le_one
  capped := fun _ => min_le_right _ _
  prop := by
    intro i j hj
    rcases lt_or_ge (b j) (dist i j) with h | h
    · exact (min_le_left _ _).trans (prop i j h)
    · apply (min_le_right _ _).trans
      by_contra! h'
      exact (not_le_of_gt hj) (le_min h h'.le)
  positive := by
    intro i hi hl hr
    rw [add_min]
    exact le_min (pos i hi hl hr) (by linarith only [hl, ord.valid i hi])

namespace Arm

variable (a : Arm V)

def Keep (i : ℕ) : Prop := i ≤ a.n ∧ a.r i < 1/2

/-- The position-dependent condition for a raised threshold. -/
def Raise (U : ℝ) (j k : ℕ) (p : ℝ) : Prop :=
  a.Keep k ∧ j < k ∧ dist (a.site j) (a.site k) ≤ a.c (a.site j) ∧
  a.r j + a.c (a.site j) < a.l k ∧ a.r k - a.l j < 1 ∧
  (p ≤ -U ∨ 2 * a.r k - p < 1)

def positions (z U : ℝ) (test : ℝ → Prop) : Set ℝ :=
  {p | p = a.o ∨ ∃ j, a.Keep j ∧ a.c (a.site j) < z ∧ a.o ≤ p ∧ p ≤ a.l j ∧
    test (a.r j + a.c (a.site j)) ∧ ∀ k, a.Raise U j k p → test (a.l k)}

/-- The vertical cutoff and the negative of its right limit at zero. -/
def env (z U x : ℝ) : ℝ := sSup (a.positions z U (· < x))
def boundary (z U : ℝ) : ℝ := -sSup (a.positions z U (· ≤ 0))

def row (z U y : ℝ) : Set ℝ :=
  {x | x = y ∨ y < x ∧ x ≤ 1 ∧ a.env z U x < y}

def horiz (z U y : ℝ) : ℝ := sSup (a.row z U y) - y

variable {a} {z U x y t p : ℝ} {i j k : ℕ}

theorem positions_nonempty (a : Arm V) (z U : ℝ) (test : ℝ → Prop) :
    (a.positions z U test).Nonempty := ⟨a.o, Or.inl rfl⟩

theorem positions_bdd (a : Arm V) (z U : ℝ) (test : ℝ → Prop) :
    BddAbove (a.positions z U test) := by
  refine ⟨1/2, ?_⟩
  rintro p (e | ⟨j, hj, _, _, hp, _, _⟩)
  · linarith only [a.anchor, e]
  · exact hp.trans ((a.ord.valid j hj.1).trans hj.2.le)

theorem threshold_mono {z' : ℝ} {f g : ℝ → Prop}
    (hz : z ≤ z') (hfg : ∀ r, f r → g r) :
    sSup (a.positions z U f) ≤ sSup (a.positions z' U g) := by
  apply csSup_le_csSup (a.positions_bdd _ _ _) (a.positions_nonempty _ _ _)
  rintro p (e | ⟨j, hj, hc, ho, hp, h, ht⟩)
  · exact Or.inl e
  · exact Or.inr ⟨j, hj, hc.trans_le hz, ho, hp, hfg _ h, fun k hk => hfg _ (ht k hk)⟩

theorem env_mono (a : Arm V) (z U : ℝ) : Monotone (a.env z U) :=
  fun _ _ h => threshold_mono le_rfl (fun _ hx => hx.trans_le h)

theorem boundary_mono (a : Arm V) (U : ℝ) {z' : ℝ} (hz : z ≤ z') :
    a.boundary z' U ≤ a.boundary z U :=
  neg_le_neg (threshold_mono hz (fun _ hx => hx))

theorem env_le_zero (a : Arm V) (z U : ℝ) (hx : x ≤ 1) : a.env z U x ≤ 0 := by
  apply csSup_le (a.positions_nonempty _ _ _)
  rintro p (e | ⟨j, hj, _, _, hp, hc, _⟩)
  · exact e ▸ a.anchor
  · by_contra! h
    exact (not_le_of_gt (hc.trans_le hx)) (a.positive j hj.1 (h.trans_le hp) hj.2)

/-- Either cutoff forces both widths to cover twice the label deficit. -/
theorem raise_width (hz : z ≤ 713/1000) (h : a.Raise U j k p) :
    2*(z - a.c (a.site j)) ≤ a.r j - a.l j ∧
    2*(z - a.c (a.site j)) ≤ a.r k - a.l k := by
  obtain ⟨hk, hjk, hd, hgap, hspan, _⟩ := h
  have hm : (713/1000)*1 ≤ dist (a.site j) (a.site k) +
      min (a.r j - a.l j) (a.r k - a.l k) / 2 := by
    by_contra! hbad
    have h' := a.pairs j k hjk hk.1 hspan hbad
    linarith only [h', hd, hgap]
  have hb : 2*(z - a.c (a.site j)) ≤ min (a.r j - a.l j) (a.r k - a.l k) := by
    linarith only [hm, hz, hd]
  exact le_min_iff.mp hb

private theorem single_envelope (hk : a.Keep k) (hz : z ≤ 713/1000)
    (hp : p ∈ a.positions z U (· < a.l k)) :
    a.c (a.site k) ≤ a.r k - p ∨ z ≤ a.r k - p ∧ 1 ≤ 2*a.r k - p := by
  rcases hp with e | ⟨j, hj, hc, _, hpl, hgap, hcut⟩
  · left
    rw [e]
    exact (a.upper _).trans ((dist_comm _ _).le.trans (a.outside _ hk.1))
  · have hjk : j < k := by
      by_contra! h
      linarith only [a.ord.left k j h hj.1, a.ord.valid j hj.1, a.nn (a.site j), hgap]
    rcases lt_or_ge (a.c (a.site j)) (dist (a.site j) (a.site k)) with hd | hd
    · left
      rw [dist_comm] at hd
      have h := a.prop _ _ hd
      rw [dist_comm] at h
      linarith only [h, hpl, a.ord.outer j k hjk.le hk.1]
    rcases lt_or_ge (a.r k - a.l j) 1 with hspan | hspan
    · right
      have hbad : ¬ (p ≤ -U ∨ 2 * a.r k - p < 1) := by
        intro h
        exact (lt_irrefl _) (hcut k ⟨hk, hjk, hd, hgap, hspan, h⟩)
      have hraise : a.Raise U j k (-U) :=
        ⟨hk, hjk, hd, hgap, hspan, Or.inl le_rfl⟩
      have hw := (raise_width hz hraise).1
      exact ⟨by linarith only [hw, hgap, hpl, a.ord.valid k hk.1, hc],
        le_of_not_gt (fun h => hbad (Or.inr h))⟩
    · left
      linarith only [hspan, hpl, a.capped (a.site k)]

/-- Both label bounds, including the stronger envelope needed on the
middle negative rows. The last inequality is used at positive sites. -/
theorem envelope (hk : a.Keep k) (hz : z ≤ 713/1000) (hy : y ≤ a.l k) :
    min (a.c (a.site k)) z ≤ a.r k - a.env z U y ∧
    min (a.c (a.site k)) (1 - a.r k) ≤ a.r k - a.env z U y ∧
    (0 < a.l k → 1 ≤ 2 * a.r k - a.env z U y) := by
  have bound (v : ℝ) (hv : ∀ p ∈ a.positions z U (· < a.l k), v ≤ a.r k - p) :
      v ≤ a.r k - a.env z U y := by
    have h : a.env z U (a.l k) ≤ a.r k - v :=
      csSup_le (a.positions_nonempty _ _ _) fun p hp => by linarith only [hv p hp]
    linarith only [h, a.env_mono z U hy]
  refine ⟨bound _ ?_, bound _ ?_, ?_⟩
  · intro p hp
    rcases single_envelope hk hz hp with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans h.1
  · intro p hp
    rcases single_envelope hk hz hp with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith only [h.2])
  · intro hpos
    have h := a.positive k hk.1 hpos hk.2
    have h' := bound (1 - a.r k) (by
      intro p hp
      rcases single_envelope hk hz hp with h₁ | h₁
      · linarith only [h, h₁]
      · linarith only [h₁.2])
    linarith only [h']

/-- The first positive interval pins the boundary to the left of -U. -/
theorem boundary_bounds (hi : a.Keep i) (hpos : 0 < a.l i)
    (hU : U = 1 - 2*a.r i) (hz : z ≤ 713/1000) :
    U ≤ a.boundary z U ∧ a.boundary z U ≤ -a.o := by
  have h : -a.boundary z U ≤ a.env z U (a.l i) := by
    rw [boundary, neg_neg]
    exact threshold_mono le_rfl (fun _ hx => hx.trans_lt hpos)
  constructor
  · linarith only [h, hU, (envelope (U := U) hi hz le_rfl).2.2 hpos]
  · exact neg_le_neg (le_csSup (a.positions_bdd _ _ _) (Or.inl rfl))

/-- The denominator of the bridge is controlled by a coordinate
witness. Working directly with all admitted positions avoids an
attainment argument for the supremum. -/
theorem bridge (hi : a.Keep i) (hpos : 0 < a.l i) (hU : U = 1 - 2*a.r i)
    (hM : a.boundary (713/1000) U < (1+U)/2) (hz : z ≤ 713/1000)
    (hji : j ≤ i) (hlj : -U < a.l j) :
    (1 + U)/2 - a.boundary z U ≤ a.r j + a.c (a.site j) := by
  have hci : (1+U)/2 ≤ a.c (a.site i) := by
    linarith only [hU, a.positive i hi.1 hpos hi.2]
  have hd : dist (a.site j) (a.site i) ≤ a.c (a.site j) := by
    by_contra! hd'
    rw [dist_comm] at hd'
    have h := a.prop _ _ hd'
    rw [dist_comm] at h
    linarith only [h, hci, a.ord.outer j i hji hi.1, hlj, hU]
  let v := a.r j + a.c (a.site j) - (1+U)/2
  let w := -((1+U)/2)
  have hb : -a.boundary (713/1000) U ≤ max v w := by
    rw [boundary, neg_neg]
    apply csSup_le (a.positions_nonempty _ _ _)
    rintro p (e | ⟨k, hk, _, _, hpk, hzero, htest⟩)
    · apply le_max_of_le_left
      have hiu := a.upper (a.site i)
      rw [dist_comm] at hiu
      unfold v
      linarith only [hiu, hci, dist_triangle a.ext (a.site j) (a.site i),
        a.outside j (hji.trans hi.1), hd, e]
    · rcases lt_or_ge (a.r i - a.l k) 1 with hspan | hspan
      · apply le_max_of_le_left
        have hki : k < i := by
          by_contra! h
          linarith only [a.ord.left i k h hk.1, a.ord.valid k hk.1,
            a.nn (a.site k), hzero, hpos]
        have hdk : a.c (a.site k) < dist (a.site k) (a.site i) := by
          by_contra! h
          have hraise : a.Raise U k i p :=
            ⟨hi, hki, h, hzero.trans_lt hpos, hspan, by
              rcases le_or_gt p (-U) with hp | hp
              · exact Or.inl hp
              · exact Or.inr (by linarith only [hp, hU])⟩
          exact (not_le_of_gt hpos) (htest i hraise)
        rw [dist_comm] at hdk
        have h := a.prop _ _ hdk
        rw [dist_comm] at h
        have hkj : k ≤ j := by
          by_contra! hlt
          linarith only [a.ord.left j k hlt.le hk.1, h, hci, hlj, hU,
            a.ord.outer k i hki.le hi.1]
        unfold v
        linarith only [h, hci, dist_triangle (a.site k) (a.site j) (a.site i),
          a.ord.outer k j hkj (hji.trans hi.1), hd, hpk]
      · apply le_max_of_le_right
        unfold w
        linarith only [hpk, hspan, hU]
  have hv : -a.boundary (713/1000) U ≤ v := by
    rcases le_total v w with hvw | hvw
    · rw [max_eq_right hvw] at hb
      unfold w at hb
      linarith only [hb, hM]
    · rw [max_eq_left hvw] at hb
      exact hb
  unfold v at hv
  linarith only [hv, a.boundary_mono U hz]

theorem row_bdd (a : Arm V) (z U y : ℝ) : BddAbove (a.row z U y) := by
  refine ⟨max y 1, ?_⟩
  rintro x (e | ⟨_, hx, _⟩)
  · exact e.le.trans (le_max_left _ _)
  · exact hx.trans (le_max_right _ _)

theorem horiz_le (a : Arm V) (z U : ℝ) (hy : y ≤ 1) :
    a.horiz z U y ≤ 1-y := by
  unfold horiz
  suffices h : sSup (a.row z U y) ≤ 1 by linarith only [h]
  apply csSup_le (show (a.row z U y).Nonempty from ⟨y, Or.inl rfl⟩)
  rintro x (e | ⟨_, hx, _⟩)
  · exact e.le.trans hy
  · exact hx

theorem horiz_pos (a : Arm V) (z U : ℝ) (hy : 0 < y) (hy1 : y ≤ 1) :
    a.horiz z U y = 1-y := by
  refine le_antisymm (a.horiz_le z U hy1) ?_
  have hmem : 1 ∈ a.row z U y := by
    rcases hy1.eq_or_lt with e | h
    · exact Or.inl e.symm
    · exact Or.inr ⟨h, le_rfl, (a.env_le_zero z U le_rfl).trans_lt hy⟩
  unfold horiz
  linarith only [le_csSup (a.row_bdd z U y) hmem]

theorem reaches (hi : a.Keep i) (hpos : 0 < a.l i)
    (hU : U = 1 - 2*a.r i) (hz : z ≤ 713/1000) (ht : 0 < t) (htu : t < U) :
    t ≤ a.horiz z U (-t) := by
  have h₁ : a.env z U 0 ≤ -a.boundary z U := by
    rw [boundary, neg_neg]
    exact threshold_mono le_rfl (fun _ hx => hx.le)
  have hmem : 0 ∈ a.row z U (-t) := by
    exact Or.inr ⟨neg_neg_of_pos ht, zero_le_one, by
      linarith only [h₁, (boundary_bounds hi hpos hU hz).1, htu]⟩
  unfold horiz
  linarith only [le_csSup (a.row_bdd z U (-t)) hmem]

/-- Any admitted position above y precludes the corresponding point of
its horizontal row. -/
private theorem excludes (hx : x ∈ a.row z U y)
    (hp : p ∈ a.positions z U (· < x)) (hpy : y < p) (hyx : y < x) : False := by
  rcases hx with e | ⟨_, _, h⟩
  · exact (ne_of_gt hyx) e
  · exact (not_le_of_gt h) (hpy.le.trans (le_csSup (a.positions_bdd _ _ _) hp))

/-- A nearby site bounds the horizontal extent of an unraised row. -/
theorem row_site (hj : a.Keep j) (hz : z ≤ 713/1000) (hy : y < a.l j) :
    a.horiz z U y ≤ a.r j - y + a.c (a.site j) ∨
      2*(z - a.c (a.site j)) ≤ a.r j - y := by
  by_cases hw : 2*(z - a.c (a.site j)) ≤ a.r j - y
  · exact Or.inr hw
  left
  have hc : a.c (a.site j) < z := by
    linarith only [hw, hy, a.ord.valid _ hj.1]
  have hsup : sSup (a.row z U y) ≤ a.r j + a.c (a.site j) := by
    apply csSup_le (show (a.row z U y).Nonempty from ⟨y, Or.inl rfl⟩)
    intro x hx
    by_contra! hx'
    have hyx : y < x := by linarith only [hx', hy, a.ord.valid _ hj.1, a.nn (a.site j)]
    apply excludes hx _ hy hyx
    refine Or.inr ⟨j, hj, hc, a.start.trans (a.ord.left 0 j (Nat.zero_le _) hj.1),
      le_rfl, hx', ?_⟩
    intro k hk
    linarith only [hw, (raise_width hz hk).1, hy]
  unfold horiz
  linarith only [hsup]

/-- Middle-row alternative. A strict test point beyond both candidate
bounds would admit a position just above the row. -/
theorem middle_alternatives (hj : a.Keep j) (hz : z ≤ 713/1000)
    (hy : -t < a.l j) (htu : t < U) (ho : a.o ≤ -t) :
    z ≤ a.c (a.site j) ∨ a.horiz z U (-t) ≤ a.r j + t + a.c (a.site j) ∨
      a.horiz z U (-t) ≤ (1+t)/2-2*(z-a.c (a.site j)) := by
  rcases le_or_gt z (a.c (a.site j)) with h | hc
  · exact Or.inl h
  right
  let b := max (a.r j + a.c (a.site j)) ((1-t)/2-2*(z-a.c (a.site j)))
  have hsup : sSup (a.row z U (-t)) ≤ b := by
    apply csSup_le (show (a.row z U (-t)).Nonempty from ⟨-t, Or.inl rfl⟩)
    intro x hx
    by_contra! hx'
    obtain ⟨h₁, h₂⟩ := max_lt_iff.mp hx'
    have hyx : -t < x := by linarith only [h₁, hy, a.ord.valid _ hj.1, a.nn (a.site j)]
    have ht : -t < min (a.l j) (2*x+4*(z-a.c (a.site j))-1) :=
      lt_min hy (by linarith only [h₂])
    obtain ⟨p, hp, hp'⟩ := exists_between ht
    apply excludes hx _ hp hyx
    refine Or.inr ⟨j, hj, hc, ho.trans hp.le, (lt_min_iff.mp hp').1.le, h₁, ?_⟩
    intro k hk
    have hcond := hk.2.2.2.2.2
    rcases hcond with h | h
    · linarith only [h, hp, htu]
    · linarith only [h, (raise_width hz hk).2, (lt_min_iff.mp hp').2]
  unfold horiz
  rcases le_max_iff.mp hsup with h | h
  · exact Or.inl (by linarith only [h])
  · exact Or.inr (by linarith only [h])

end Arm
end OrdinalMST.Window
