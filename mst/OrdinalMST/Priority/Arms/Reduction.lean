import OrdinalMST.Priority.Arms.Assembly
import OrdinalMST.Priority.Arms.Copies
import OrdinalMST.Priority.Labels.Cuts
import OrdinalMST.Priority.Padding
import OrdinalMST.Priority.Instance

/-! # Reduction to the two canonical label orders

The reduction separates the finite construction on canonical labels
from the Ramsey, padding, perturbation, and limit arguments.
The construction is proved in Priority.Force.
-/
noncomputable section
namespace OrdinalMST.Priority.Arms
open scoped Classical

/-- One finite, integer-scaled block, before padding. The scale L is its
diameter. C bounds the number of edge perturbations charged to the
comparison tree. The block must work even if the scan interleaves
unrelated work outside A. -/
def BlockOn {n : ℕ} (p : Fin n → Fin n → ℕ) (A : Finset (Fin n)) (b : Cost) : Prop :=
  ∃ (g : Table (Fin n)) (L : ℕ) (C : ℝ), 0 < L ∧ On g A L ∧
    ∀ [PseudoMetricSpace (Fin n)] {δ : ℝ} (σ : Scan (Fin n)), 0 < δ → Strict (Fin n) →
      Realizes g p A δ → Closed A → Follows p σ →
      Charged σ A (L * selected b) ∧ Budget A (L * b.M + C * δ)

def copied {b : Cost} {n : ℕ} (D : Design b) (π : Fin n → D.Site)
    (tag : Fin n → Fin n → ℕ) : Table (Fin n) :=
  ⟨fun x y => D.space.d (π x) (π y), tag⟩

/-- The combinatorial obligation for a particular design. Each original
site has at least one label. Only the assignment of copies to labels
and the ordering of ties are free. -/
def Forces {b : Cost} {n : ℕ} (D : Design b) (p : Fin n → Fin n → ℕ)
    (A : Finset (Fin n)) : Prop :=
  ∃ (π : Fin n → D.Site) (tag : Fin n → Fin n → ℕ),
    (∀ x, ∃ i ∈ A, π i = x) ∧ (∀ i ∈ A, ∀ j ∈ A, tag i j = tag j i) ∧
    ∀ [PseudoMetricSpace (Fin n)] {δ : ℝ} (σ : Scan (Fin n)), 0 < δ → Strict (Fin n) →
      Realizes (copied D π tag) p A δ → Closed A → Follows p σ → Hits σ A π D.need

/-- An assignment of copies on the selected labels alone. The Boolean
chooses the smaller-endpoint rule when true and the larger-endpoint
rule when false. This statement involves only finite orders. -/
def Arrangement {b : Cost} (D : Design b) (m : ℕ) (low : Bool) : Prop :=
  ∃ (π : Fin m → D.Site) (tag : Fin m → Fin m → ℕ), Function.Surjective π ∧
    (∀ i j, tag i j = tag j i) ∧
    ∀ r, Local (copied D π tag) low r →
      ∀ x y, D.need x y → ∃ i j, π i = x ∧ π j = y ∧ Accepted r i j

/-- The finite construction quantifies over the two canonical rules only. -/
def Forcing : Prop :=
  ∀ h j : ℕ, ∃ m : ℕ, 6 ≤ m ∧ ∀ low, Arrangement (design h j) m low

theorem Arrangement.extend {b : Cost} {n m : ℕ} [Nonempty (Fin m)]
    {p : Fin n → Fin n → ℕ} {D : Design b} {low : Bool}
    (arr : Arrangement D m low) (hp : Fixed p) {e : Fin m → Fin n}
    (he : Function.Injective e) (pat : Pattern p e True True (low = true)) :
    Forces D p (Finset.univ.image e) := by
  obtain ⟨π,tag,onto,sym,accept⟩ := arr
  let f := Function.invFun e
  have undo (i) : f (e i) = i := Function.leftInverse_invFun he i
  let t := fun i j => tag (f i) (f j)
  have mem (i) : e i ∈ Finset.univ.image e := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨π ∘ f,t,?_,fun i _ j _ => sym (f i) (f j),?_⟩
  · intro x
    obtain ⟨i,rfl⟩ := onto x
    exact ⟨e i, mem i, by simp [undo]⟩
  intro _ δ σ _ _ real cl run
  have localRank : Local (copied D π tag) low (restricted σ e) :=
    local_of_scan hp he pat σ run cl real
      (fun i j => by simp [copied,undo]) (fun i j => by simp [copied,t,undo])
  intro x y h
  obtain ⟨i,j,rfl,rfl,ac⟩ := accept _ localRank x y h
  exact ⟨e i,mem i,e j,mem j,by simp [undo],by simp [undo],lift_accepted he cl ac⟩

theorem Forces.costs {b : Cost} {n : ℕ} {D : Design b}
    {p : Fin n → Fin n → ℕ} {A : Finset (Fin n)} (force : Forces D p A) : BlockOn p A b := by
  obtain ⟨π,tag,onto,sym,hit⟩ := force
  refine ⟨copied D π tag, D.L, 2 * A.card - 1, D.pos, ?_, ?_⟩
  · exact ⟨fun _ => D.space.zero _, fun _ _ => D.space.comm _ _,
      fun {i j} hi hj => sym i hi j hj, fun _ _ _ => D.space.tri _ _ _,
      fun _ _ => D.space.bound _ _⟩
  intro _ δ σ pos str r cl run
  have tr := hit σ pos str r cl run
  have cost := D.layout.account D.space.zero pos onto
    (fun _ hi _ hj => r.low hi hj) (fun _ hi _ hj => r.high hi hj) tr
  simpa using cost

theorem lift_block {n : ℕ} {p : Fin n → Fin n → ℕ} {A : Finset (Fin n)}
    {b : Cost} {r : ℝ} (hp : Fixed p) (hne : A.Nonempty) (blk : BlockOn p A b)
    (hr : 0 ≤ r) (gap : r * (b.M + 1) < selected b) : Hard p r := by
  obtain ⟨g,L,C,pos,hg,cost⟩ := blk
  have strict : r * ((L : ℝ) * b.M + L) < L * selected b := by
    have lt := mul_lt_mul_of_pos_left gap (show 0 < (L : ℝ) by exact_mod_cast pos)
    linarith only [lt]
  apply hard_of_table (C := C + Fintype.card (Fin n) + 1) hp hg.pad hr strict
  intro _ δ σ hδ str real run
  obtain ⟨rA,cl⟩ := unpad hg real
  obtain ⟨out,hb⟩ := cost σ hδ str rA cl run
  constructor
  · obtain ⟨E,s,_,c⟩ := out
    exact ⟨E,s,fun _ _ => ⟨Finset.mem_univ _,Finset.mem_univ _⟩,c⟩
  · exact (pad_budget hne hδ real hb).mono (by apply le_of_eq; ring)

/-- Pass from finite arrangements to the paper's quantifiers.
The theorem Arms.lower_bound supplies the construction. -/
theorem lower_of_forcing (build : Forcing) (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin n → Fin n → ℕ, Fixed p → Hard p (118/55 - ε) := by
  obtain ⟨h,j,h1,lt⟩ := gap (min ε 1) (lt_min pos zero_lt_one)
  cases h with
  | zero => omega
  | succ h =>
    obtain ⟨m,hm,blocks⟩ := build h j
    obtain ⟨N,labels⟩ := canonical_labels m hm
    refine ⟨N,?_⟩
    intro n size p hp
    obtain ⟨e,he,canon⟩ := labels n size p hp
    have nonempty : (Finset.univ.image e).Nonempty :=
      ⟨e ⟨0,by omega⟩,Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩⟩
    have hr : 0 ≤ 118/55 - min ε 1 := by linarith only [min_le_right ε 1]
    letI : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
    have hits : Forces (design h j) p (Finset.univ.image e) := by
      rcases canon with c|c
      · exact (blocks true).extend hp he (by simpa using c)
      · exact (blocks false).extend hp he (by simpa using c)
    exact (lift_block hp nonempty hits.costs hr lt).mono
      (sub_le_sub_left (min_le_left ε 1) _)

end OrdinalMST.Priority.Arms
end
