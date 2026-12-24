import OrdinalMST.Core.Enumeration
import Mathlib.Topology.MetricSpace.Defs

/-! # Highest-priority available edge first

Smaller priority numbers win. There is no restriction on how ranks of
disjoint pairs compare, except for the choice among available edges.
All distances considered by the lower bound are globally distinct.
-/
namespace OrdinalMST.Priority
variable {V : Type*}

structure Fixed (p : V → V → ℕ) : Prop where
  symm : ∀ x y, p x y = p y x
  distinct : DistinctRanks p

variable [PseudoMetricSpace V]

def Strict (V : Type*) [PseudoMetricSpace V] : Prop :=
  ∀ {a b x y : V}, a ≠ b → x ≠ y → dist a b = dist x y →
    (a = x ∧ b = y) ∨ (a = y ∧ b = x)

/-- Every strictly shorter incident edge was processed before step k. -/
def Ready (r : V → V → ℕ) (k : ℕ) (x y : V) : Prop :=
  ∀ z, x ≠ z → dist x z < dist x y → r x z < k

/-- Test availability at both ends, just before scanning ab. -/
def Follows (p : V → V → ℕ) (σ : Scan V) : Prop :=
  ∀ {a b x y : V}, a ≠ b → x ≠ y → σ.rank a b < σ.rank x y →
  Ready σ.rank (σ.rank a b) x y → Ready σ.rank (σ.rank a b) y x →
  p a b ≤ p x y

/-- Orders maintained during the construction, restricted to unprocessed pairs. -/
private def Available (s : Finset (V × V)) (x y : V) : Prop :=
  (∀ z, (x,z) ∈ s → dist x y ≤ dist x z) ∧
  (∀ z, (y,z) ∈ s → dist y x ≤ dist y z)

private theorem schedule (p : V → V → ℕ) (hp : Fixed p)
    (s : Finset (V × V)) (hs : ∀ x y, (x,y) ∈ s → (y,x) ∈ s)
    (loop : ∀ x y, (x,y) ∈ s → x ≠ y) :
    ∃ r : V → V → ℕ, (∀ x y, r x y = r y x) ∧
      (∀ a b x y, (a,b) ∈ s → (x,y) ∈ s → r a b = r x y → p a b = p x y) ∧
      (∀ x y z, (x,y) ∈ s → (x,z) ∈ s → dist x y < dist x z → r x y < r x z) ∧
      ∀ a b x y, (a,b) ∈ s → (x,y) ∈ s → r a b < r x y →
        (∀ z, (x,z) ∈ s → dist x z < dist x y → r x z < r a b) →
        (∀ z, (y,z) ∈ s → dist y z < dist y x → r y z < r a b) →
        p a b ≤ p x y := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨⟨u,v⟩, huv, hu⟩ := s.exists_min_image (fun e => dist e.1 e.2) h
      let t := s.filter (fun e => Available s e.1 e.2)
      have hv : (u,v) ∈ t := Finset.mem_filter.mpr ⟨huv,
        fun z hz => hu (u,z) hz, fun z hz => by rw [dist_comm v u]; exact hu (v,z) hz⟩
      obtain ⟨⟨i,j⟩, hij, hi⟩ := t.exists_min_image (fun e => p e.1 e.2) ⟨_,hv⟩
      obtain ⟨hij', hi', hj'⟩ : (i,j) ∈ s ∧ Available s i j := Finset.mem_filter.mp hij
      let d := s.filter (fun e => p e.1 e.2 ≠ p i j)
      have mem (x y : V) : (x,y) ∈ d ↔ (x,y) ∈ s ∧ p x y ≠ p i j := Finset.mem_filter
      have sub : d ⊂ s := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
        ⟨(i,j), hij', fun h => ((mem i j).mp h).2 rfl⟩
      have sym (x y : V) (h : (x,y) ∈ d) : (y,x) ∈ d := by
        obtain ⟨h1,h2⟩ := (mem x y).mp h
        exact (mem y x).mpr ⟨hs x y h1, by rw [hp.symm]; exact h2⟩
      obtain ⟨r, rs, rd, rl, rg⟩ := ih d sub sym (fun x y h => loop x y ((mem x y).mp h).1)
      let f := fun x y => if p x y = p i j then 0 else r x y + 1
      have tail {x y} (h : (x,y) ∈ d) : f x y = r x y + 1 :=
        if_neg ((mem x y).mp h).2
      have head {x y} (h : p x y = p i j) : f x y = 0 := if_pos h
      refine ⟨f, fun x y => by unfold f; rw [hp.symm x y, rs x y], ?_, ?_, ?_⟩
      · intro a b x y hab hxy eq
        by_cases ha : p a b = p i j <;> by_cases hx : p x y = p i j
        · exact ha.trans hx.symm
        · simp [f, ha, hx] at eq
        · simp [f, ha, hx] at eq
        · exact rd a b x y ((mem _ _).mpr ⟨hab,ha⟩) ((mem _ _).mpr ⟨hxy,hx⟩)
            (by simpa [f, ha, hx] using eq)
      · intro x y z hy hz lt
        have hz' : p x z ≠ p i j := by
          intro he
          rcases hp.distinct (loop x z hz) (loop i j hij') he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact lt.not_ge (hi' y hy)
          · exact lt.not_ge (hj' y hy)
        have hzD := (mem _ _).mpr ⟨hz,hz'⟩
        rw [tail hzD]
        by_cases h : p x y = p i j
        · rw [head h]; omega
        have hyD := (mem _ _).mpr ⟨hy,h⟩
        rw [tail hyD]
        exact Nat.succ_lt_succ (rl x y z hyD hzD lt)
      · intro a b x y ha hx lt hx' hy'
        by_cases h : p a b = p i j
        · rw [head h] at hx' hy'
          rw [h]
          exact hi (x,y) (Finset.mem_filter.mpr ⟨hx,
            fun z hz => le_of_not_gt fun q => Nat.not_lt_zero _ (hx' z hz q),
            fun z hz => le_of_not_gt fun q => Nat.not_lt_zero _ (hy' z hz q)⟩)
        have haD := (mem _ _).mpr ⟨ha,h⟩
        have hn : p x y ≠ p i j := fun he => Nat.not_lt_zero _ ((head he) ▸ lt)
        have hxD := (mem _ _).mpr ⟨hx,hn⟩
        rw [tail hxD, tail haD] at lt
        refine rg a b x y haD hxD (Nat.lt_of_succ_lt_succ lt) ?_ ?_
        · intro z hz hl
          have q := hx' z ((mem _ _).mp hz).1 hl
          rw [tail hz, tail haD] at q
          exact Nat.lt_of_succ_lt_succ q
        · intro z hz hl
          have q := hy' z ((mem _ _).mp hz).1 hl
          rw [tail hz, tail haD] at q
          exact Nat.lt_of_succ_lt_succ q
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ _ => 0, by simp⟩

theorem exists_scan [Fintype V] {p : V → V → ℕ} (hp : Fixed p) :
    ∃ σ : Scan V, Follows p σ := by
  classical
  let s := (Finset.univ : Finset (V × V)).filter (fun e => e.1 ≠ e.2)
  have mem (x y : V) : (x,y) ∈ s ↔ x ≠ y := by simp [s]
  obtain ⟨r, rs, rd, rl, rg⟩ := schedule p hp s
    (fun x y h => (mem _ _).mpr ((mem _ _).mp h).symm)
    (fun x y h => (mem _ _).mp h)
  have distinct : DistinctRanks r := fun h k he =>
    hp.distinct h k (rd _ _ _ _ ((mem _ _).mpr h) ((mem _ _).mpr k) he)
  have legal : LegalOrder r :=
    ⟨rs, fun h k => rl _ _ _ ((mem _ _).mpr h) ((mem _ _).mpr k)⟩
  obtain ⟨es,h1,h2,h3⟩ := enumerate_pairs r rs distinct
  refine ⟨⟨r,legal,distinct,es,h1,h2,h3⟩, ?_⟩
  intro a b x y ha hx hl h k
  exact rg a b x y ((mem _ _).mpr ha) ((mem _ _).mpr hx) hl
    (fun z hz => h z ((mem _ _).mp hz)) (fun z hz => k z ((mem _ _).mp hz))

end OrdinalMST.Priority
