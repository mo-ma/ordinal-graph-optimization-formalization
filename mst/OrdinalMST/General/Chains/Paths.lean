import OrdinalMST.General.Chains.Progress

/-!
# Indexing each comparison chain

Index zero is a copy of the chain top. The positive indices represent
exactly the incoming edges owned by the chain, in parent-to-child order.
-/

noncomputable section

namespace OrdinalMST.RootedTree

open scoped Classical

variable {V : Type*} [PseudoMetricSpace V] [Fintype V] (T : RootedTree V)

/-- An indexed chain, including its top and its virtual end weight. -/
structure Path (h : V) where
  head : T.IsHead h
  N : ℕ
  positive : 0 < N
  site : Fin (N + 1) → V
  inj : Function.Injective site
  zero : site 0 = T.parent h
  last : site (Fin.last N) = T.tip h
  owned {i : Fin (N + 1)} : 0 < i → site i ≠ T.root ∧ T.owner (site i) = h
  occurs {v : V} : v ≠ T.root → T.owner v = h → ∃ i, 0 < i ∧ site i = v
  parent {i j : Fin (N + 1)} : j.val = i.val + 1 → T.parent (site j) = site i
  right_step {i j : Fin (N + 1)} : 0 < i → j.val = i.val + 1 →
    T.right (site i) = T.weight (site j)
  right_last : T.right (site (Fin.last N)) = T.chord h / 2

variable {T} {h : V}

theorem Path.top (p : T.Path h) {i : Fin (p.N + 1)} (hi : 0 < i) :
    T.top (p.site i) = p.site 0 := by
  rw [RootedTree.top, (p.owned hi).2, p.zero]

theorem Path.chord (p : T.Path h) :
    dist (p.site 0) (p.site (Fin.last p.N)) = T.chord h := by
  rw [p.zero, p.last]
  rfl

theorem Path.mem (p : T.Path h) {i : Fin (p.N + 1)} (hi : 0 < i) :
    p.site i ∈ T.sites := T.mem_sites.mpr (p.owned hi).1

theorem Path.tip_iff (p : T.Path h) {i : Fin (p.N + 1)} (hi : 0 < i) :
    T.tip (T.owner (p.site i)) = p.site i ↔ i = Fin.last p.N := by
  rw [(p.owned hi).2, ← p.last, p.inj.eq_iff, eq_comm]

theorem Path.pred (p : T.Path h) {i : Fin (p.N + 1)} (hi : 0 < i) :
    T.parent (p.site i) = p.site ⟨i.val - 1, by omega⟩ :=
  p.parent (by simp; omega)

variable (T)

/-- A non-head edge contributes its weight to the right end of the
preceding occurrence on the same chain. -/
theorem right_of_step {v w : V} (hv : v ≠ T.root) (hw : w ≠ T.root)
    (hp : T.parent w = v) (ho : T.owner w = T.owner v) : T.right v = T.weight w := by
  have hnh : ¬ T.IsHead w := by
    intro hh
    have hd := T.below_depth (T.owner_spec v hv).2.1
    rw [← ho, hh.2] at hd
    have he := T.down hw
    rw [hp] at he
    exact (not_le_of_gt he) hd
  have hm : w ∈ T.successors v :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨T.mem_sites.mpr hw, hnh⟩, hp⟩
  have ht : T.tip (T.owner v) ≠ v := by
    intro h
    rw [T.successors_tip h] at hm
    exact Finset.notMem_empty _ hm
  have hs : T.successors v = {w} := by
    ext j
    rw [Finset.mem_singleton]
    exact ⟨fun hj => T.successor_unique hj hm, fun e => e.symm ▸ hm⟩
  simp [right, hs, T.bottoms_empty ht]

section Climb

omit [PseudoMetricSpace V] [Fintype V]

/-- The site reached after n upward steps. -/
private def climb (v : V) : ℕ → V
  | 0 => v
  | n + 1 => T.parent (climb v n)

private theorem climb_add (v : V) (i j : ℕ) :
    T.climb v (i+j) = T.climb (T.climb v i) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [climb]
    exact congrArg T.parent ih

private theorem climb_root (n : ℕ) : T.climb T.root n = T.root := by
  induction n with
  | zero => rfl
  | succ n ih => rw [climb, ih, T.fixed]

private theorem climb_below (v : V) (n : ℕ) : T.Below v (T.climb v n) := by
  induction n with
  | zero => exact T.below_self _
  | succ n ih => exact T.below_trans ih (T.below_parent _)

private theorem climb_of_below {v w : V} (hb : T.Below v w) :
    ∃ n, T.climb v n = w := by
  induction hb with
  | refl => exact ⟨0, rfl⟩
  | @tail a b _ e ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n+1, (congrArg T.parent hn).trans e⟩

private theorem below_climbs {i j : ℕ} (v : V) (hij : i ≤ j) :
    T.Below (T.climb v i) (T.climb v j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [T.climb_add]
  exact T.climb_below _ _

private theorem climb_ne {n i : ℕ} {v : V} (hn : T.climb v n ≠ T.root) (hi : i ≤ n) :
    T.climb v i ≠ T.root := by
  intro he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact hn (by rw [T.climb_add, he, T.climb_root])

/-- Prior to reaching the root all upward steps are strict, so in
particular the chain cannot repeat an occurrence. -/
private theorem climb_lt {n i j : ℕ} {v : V} (hn : T.climb v n ≠ T.root)
    (hi : i ≤ n) (hij : i < j) : T.depth (T.climb v j) < T.depth (T.climb v i) :=
  (T.below_depth (T.below_climbs v (show i + 1 ≤ j from hij))).trans_lt
    (T.down (T.climb_ne hn hi))

end Climb

/-- Reverse the parent walk from the chosen tip to the head and prepend
the top. The path may have just one edge, and metric ties are unrestricted. -/
theorem paths (h : V) (hh : T.IsHead h) : Nonempty (T.Path h) := by
  obtain ⟨m, hm⟩ := T.climb_of_below (T.tip_below h)
  have hn : T.climb (T.tip h) m ≠ T.root := by rw [hm]; exact hh.1
  let site (i : Fin (m + 1 + 1)) := T.climb (T.tip h) (m + 1 - i.val)
  have hz : site 0 = T.parent h := by
    change T.climb (T.tip h) (m + 1) = T.parent h
    exact congrArg T.parent hm
  have ht : site (Fin.last (m + 1)) = T.tip h := by
    simp [site, climb]
  have strict {i j : Fin (m+1+1)} (hij : i < j) :
      T.depth (site i) < T.depth (site j) :=
    T.climb_lt hn (by omega) (by omega)
  have hinj : Function.Injective site := by
    intro i j he
    rcases lt_trichotomy i j with hlt | heq | hgt
    · exact False.elim ((ne_of_lt (strict hlt)) (congrArg T.depth he))
    · exact heq
    · exact False.elim ((ne_of_lt (strict hgt)) (congrArg T.depth he.symm))
  have hown {i : Fin (m+1+1)} (hi : 0 < i) :
      site i ≠ T.root ∧ T.owner (site i) = h := by
    have hle : m + 1 - i.val ≤ m := by omega
    have hb := T.below_climbs (T.tip h) hle
    rw [hm] at hb
    exact ⟨T.climb_ne hn hle, T.owner_between hh hb (T.climb_below _ _)⟩
  have hpar {i j : Fin (m+1+1)} (he : j.val = i.val + 1) : T.parent (site j) = site i := by
    unfold site
    rw [show m + 1 - i.val = (m + 1 - j.val) + 1 by omega]
    rfl
  refine ⟨⟨hh, m+1, Nat.zero_lt_succ _, site, hinj, hz, ht, hown, ?_, hpar, ?_, ?_⟩⟩
  · intro v hv ho
    obtain ⟨_, hb, ht'⟩ := T.owner_spec v hv
    rw [ho] at hb ht'
    obtain ⟨n, he⟩ := T.climb_of_below ht'
    have hle : n ≤ m := by
      by_contra! hlt
      have hd := T.climb_lt hn le_rfl hlt
      rw [hm, he] at hd
      exact (not_le_of_gt hd) (T.below_depth hb)
    refine ⟨⟨m + 1 - n, by omega⟩, by change 0 < m + 1 - n; omega, ?_⟩
    change T.climb (T.tip h) (m + 1 - (m + 1 - n)) = v
    rw [show m + 1 - (m + 1 - n) = n by omega, he]
  · intro i j hi he
    have hj : 0 < j := by omega
    exact T.right_of_step (hown hi).1 (hown hj).1 (hpar he)
      ((hown hj).2.trans (hown hi).2.symm)
  · rw [ht, T.right_tip (T.tip_mem (T.mem_heads.mpr hh)) (by rw [T.owner_tip hh]),
      T.owner_tip hh]

end OrdinalMST.RootedTree

end
