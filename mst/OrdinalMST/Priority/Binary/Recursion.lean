import OrdinalMST.Priority.Binary.Choose
import OrdinalMST.Priority.Binary.Forcing
import OrdinalMST.Priority.Binary.Leaf
import Mathlib.Tactic.Ring

/-! # Binary examples for every fixed priority, allowing arbitrary padding -/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical
variable {V : Type*} {p : V → V → ℕ} {A B : Finset V} {h : ℕ}

def gain (h : ℕ) : ℝ := (h + 1 : ℝ) * 2 ^ h

def comparison (h : ℕ) : ℝ := ((h : ℝ) / 2 + 1) * 2 ^ h

def allowance (h n : ℕ) (δ : ℝ) : ℝ :=
  comparison h + (n + 2 ^ h - 1 : ℝ) * δ

/-- The construction is chosen before perturbation and before the scan. -/
structure Binary (p : V → V → ℕ) (g : Table V) (A : Finset V) (h : ℕ) : Prop where
  valid : Antipodal g A (2 ^ h)
  costs : ∀ [PseudoMetricSpace V] {δ : ℝ} (σ : Scan V),
    Realizes g p A δ → Closed A → Follows p σ →
    Charged σ A (gain h) ∧ Budget A (allowance h A.card δ)

theorem joined (j : Join p (2 ^ h) A B) (a : Binary p j.f A h) (b : Binary p j.g B h) :
    Binary p j.table (A ∪ B) (h+1) := by
  refine ⟨by rw [pow_succ']; exact j.valid, ?_⟩
  intro m δ σ r cl run
  obtain ⟨ac,ab⟩ := a.costs σ (Join.leftReal r) (Join.leftClosed r cl) run
  obtain ⟨bc,bb⟩ := b.costs σ (Join.rightReal r) (Join.rightClosed r cl) run
  constructor
  · refine (ac.join bc j.dis j.hu j.hv (Join.accepted r cl run)).mono ?_
    have cost := r.low (Finset.mem_union_left _ j.hu) (Finset.mem_union_right _ j.hv)
    rw [j.dc j.hu j.hv, j.tipL j.hv] at cost
    push_cast at cost
    unfold gain
    rw [pow_succ]
    push_cast
    linarith only [cost]
  · refine (ab.join bb j.ha.mem j.hb.mem).mono ?_
    have cost := r.high (Finset.mem_union_left _ j.ha.mem) (Finset.mem_union_right _ j.hb.mem)
    rw [j.cheap] at cost
    push_cast at cost
    unfold allowance comparison
    rw [Finset.card_union_of_disjoint j.dis, pow_succ]
    push_cast
    linarith only [cost]

theorem binary [Fintype V] (hp : Fixed p) (h : ℕ) (S : Finset V)
    (size : 2 * 2 ^ h ≤ S.card) : ∃ g : Table V, Binary p g S h := by
  induction h generalizing S with
  | zero =>
    obtain ⟨u,a,hu,ha,ne⟩ := Finset.one_lt_card_iff.mp (show 1 < S.card by simpa using size)
    refine ⟨leaf u, by simpa using leaf_on hu ha ne, ?_⟩
    intro m δ σ r cl _
    exact ⟨by simpa [gain] using leaf_charge σ hu ha ne r cl,
      by simpa [allowance,comparison] using leaf_cost hu ha ne r⟩
  | succ h ih =>
    rw [pow_succ] at size
    have pos : 0 < (2:ℕ) ^ h := pow_pos (by decide) _
    obtain ⟨A,sub,card⟩ := Finset.exists_subset_card_eq
      (show 2 * 2 ^ h ≤ S.card by omega)
    let B := S \ A
    have cardB : 2 * 2 ^ h ≤ B.card := by
      unfold B; rw [Finset.card_sdiff_of_subset sub]; omega
    have ha : A.Nonempty := Finset.card_pos.mp (by omega)
    have hb : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨f,hf⟩ := ih A card.ge
    obtain ⟨g,hg⟩ := ih B cardB
    have dis : Disjoint A B := Finset.disjoint_left.mpr
      fun _ h k => (Finset.mem_sdiff.mp k).2 h
    obtain ⟨j,eq1,eq2⟩ := choose_join hp pos ha hb dis hf.valid hg.valid
    have result := joined j (eq1.symm ▸ hf) (eq2.symm ▸ hg)
    have eq : A ∪ B = S := Finset.union_sdiff_of_subset sub
    rw [eq] at result
    exact ⟨_,result⟩

end OrdinalMST.Priority
end
