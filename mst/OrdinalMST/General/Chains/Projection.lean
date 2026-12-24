import OrdinalMST.General.Potential.Accounting
import OrdinalMST.Core.Labels
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Choosing the comparison chains and projecting a merge endpoint

The rooted tree is presented by its parent map, with natural-number depth
witnessing termination. Each nonroot vertex indexes its incoming edge.
A chain is named by the child on its first edge. Its top is the parent of
that child. No order on the children is needed to resolve ties.
-/

noncomputable section

namespace OrdinalMST

open scoped Classical

structure RootedTree (V : Type*) where
  root : V
  parent : V → V
  depth : V → ℕ
  fixed : parent root = root
  down : ∀ {v}, v ≠ root → depth (parent v) < depth v

namespace RootedTree

variable {V : Type*} (T : RootedTree V) {x y z : V}

/-- Reflexive ancestry, from descendant x to ancestor y. -/
def Below : V → V → Prop := Relation.ReflTransGen (fun i j => T.parent i = j)

theorem below_self (x : V) : T.Below x x := Relation.ReflTransGen.refl

theorem below_parent (x : V) : T.Below x (T.parent x) := Relation.ReflTransGen.single rfl

theorem below_trans (h : T.Below x y) (h' : T.Below y z) : T.Below x z :=
  Relation.ReflTransGen.trans h h'

theorem below_root (x : V) : T.Below x T.root := by
  by_cases hx : x = T.root
  · subst x
    exact T.below_self _
  · exact T.below_trans (T.below_parent x) (below_root (T.parent x))
termination_by T.depth x
decreasing_by exact T.down hx

theorem below_depth (h : T.Below x y) : T.depth y ≤ T.depth x := by
  induction h with
  | refl => exact le_rfl
  | @tail a b _ hstep ih =>
    change T.parent a = b at hstep
    subst b
    by_cases ha : a = T.root
    · rw [ha, T.fixed]
      exact ha ▸ ih
    · exact (T.down ha).le.trans ih

variable [Fintype V] [PseudoMetricSpace V]

/-- The subtree always contains the child itself, even when every length vanishes. -/
theorem exists_tip (h : V) :
    ∃ u, T.Below u h ∧ ∀ x, T.Below x h → dist (T.parent h) x ≤ dist (T.parent h) u := by
  let s := Finset.univ.filter (fun x => T.Below x h)
  have hs : s.Nonempty := ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.below_self h⟩⟩
  obtain ⟨u, hu, hu'⟩ := Finset.exists_max_image s (dist (T.parent h)) hs
  exact ⟨u, (Finset.mem_filter.mp hu).2, fun x hx =>
    hu' x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)⟩

/-- A farthest descendant for the first edge of each possible chain. -/
def tip (h : V) : V := Classical.choose (T.exists_tip h)

def chord (h : V) : ℝ := dist (T.parent h) (T.tip h)

theorem tip_below (h : V) : T.Below (T.tip h) h :=
  (Classical.choose_spec (T.exists_tip h)).1

theorem radius (h : T.Below x y) : dist x (T.parent y) ≤ T.chord y :=
  (dist_comm _ _).le.trans ((Classical.choose_spec (T.exists_tip y)).2 x h)

/-- Follow the parent's chain exactly when its chosen tip lies in this
child's subtree. Otherwise this edge begins a new chain. The value at
the root is a sentinel, never counted as a chain. -/
def owner (v : V) : V :=
  if _hv : v = T.root then T.root
  else
    let h := owner (T.parent v)
    if T.parent v ≠ T.root ∧ T.Below (T.tip h) v then h else v
termination_by T.depth v
decreasing_by exact T.down _hv

theorem owner_root : T.owner T.root = T.root := by
  rw [owner, dif_pos rfl]

theorem owner_rule (hv : x ≠ T.root) :
    T.owner x =
      if T.parent x ≠ T.root ∧ T.Below (T.tip (T.owner (T.parent x))) x
      then T.owner (T.parent x) else x := by
  rw [owner, dif_neg hv]

def IsHead (h : V) : Prop := h ≠ T.root ∧ T.owner h = h

/-- An incoming edge is always on the path from its chain head to its tip. -/
theorem owner_spec (x : V) (hx : x ≠ T.root) :
    T.IsHead (T.owner x) ∧ T.Below x (T.owner x) ∧ T.Below (T.tip (T.owner x)) x := by
  have h := T.owner_rule hx
  split at h
  · next hc =>
      obtain ⟨hhead, hp, _⟩ := owner_spec (T.parent x) hc.1
      rw [h]
      exact ⟨hhead, T.below_trans (T.below_parent x) hp, hc.2⟩
  · rw [h]
    exact ⟨⟨hx, h⟩, T.below_self x, T.tip_below x⟩
termination_by T.depth x
decreasing_by exact T.down hx

theorem owner_parent (hx : x ≠ T.root) (h : T.owner x ≠ x) :
    T.owner (T.parent x) = T.owner x := by
  have e := T.owner_rule hx
  split at e
  · exact e.symm
  · exact False.elim (h e)

/-- Conversely every site on the path from the first child to the
chosen tip belongs to the chain. In particular there are no gaps. -/
theorem owner_between (hh : T.IsHead y) (hx : T.Below x y)
    (ht : T.Below (T.tip y) x) : T.owner x = y := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => exact hh.2
  | @head a b hab _ ih =>
    change T.parent a = b at hab
    subst b
    have hp := ih (T.below_trans ht (T.below_parent a))
    have hpne : T.parent a ≠ T.root := by
      intro he
      rw [he, T.owner_root] at hp
      exact hh.1 hp.symm
    have ha : a ≠ T.root := fun e => hpne (by rw [e, T.fixed])
    rw [T.owner_rule ha, hp, if_pos ⟨hpne, ht⟩]

theorem owner_tip (hh : T.IsHead x) : T.owner (T.tip x) = x :=
  T.owner_between hh (T.tip_below _) (T.below_self _)

def top (v : V) : V := T.parent (T.owner v)

/-- Jumping from an occurrence to its chain top makes strict progress. -/
theorem top_down (hx : x ≠ T.root) : T.depth (T.top x) < T.depth x := by
  obtain ⟨hhead, hb, _⟩ := T.owner_spec x hx
  exact (T.down hhead.1).trans_le (T.below_depth hb)

theorem below_top (hx : x ≠ T.root) : T.Below x (T.top x) :=
  T.below_trans (T.owner_spec x hx).2.1 (T.below_parent _)

def sites : Finset V := Finset.univ.erase T.root

def heads : Finset V := Finset.univ.filter T.IsHead

def childHeads (v : V) : Finset V := T.heads.filter (fun h => T.parent h = v)

/-- The attachment is the largest chord among chains that start here.
At the root this is used only to account for the diameter. -/
def attachment (v : V) : ℝ :=
  if h : (T.childHeads v).Nonempty then (T.childHeads v).sup' h T.chord else 0

theorem attachment_nonneg (v : V) : 0 ≤ T.attachment v := by
  unfold attachment
  split
  · next h =>
      obtain ⟨i, hi⟩ := h
      exact (show 0 ≤ T.chord i from dist_nonneg).trans (Finset.le_sup' T.chord hi)
  · exact le_rfl

theorem chord_le_attachment (hh : T.IsHead x) : T.chord x ≤ T.attachment (T.parent x) := by
  have hx : x ∈ T.childHeads (T.parent x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩, rfl⟩
  rw [attachment, dif_pos (show (T.childHeads (T.parent x)).Nonempty from ⟨x, hx⟩)]
  exact Finset.le_sup' T.chord hx

/-- Find the first live occurrence, starting at x. A jump to a retired
occurrence's top preserves the distance bound by the farthest-site choice. -/
theorem search (C : V → Prop) (hr : ¬ C T.root) (x v : V) (hv : C v) (hb : T.Below x v)
    (hd : dist x v ≤ T.attachment v) :
    ∃ u, C u ∧ ¬ C (T.top u) ∧ T.Below x u ∧ dist x u ≤ T.attachment u ∧
      dist x (T.top u) ≤ T.chord (T.owner u) := by
  have hn : v ≠ T.root := fun h => hr (h ▸ hv)
  obtain ⟨hhead, hbelow, _⟩ := T.owner_spec v hn
  have hb' := T.below_trans hb hbelow
  have hd' : dist x (T.top v) ≤ T.chord (T.owner v) := T.radius hb'
  by_cases hc : C (T.top v)
  · exact search C hr x (T.top v) hc (T.below_trans hb' (T.below_parent _))
      (hd'.trans (T.chord_le_attachment hhead))
  · exact ⟨v, hv, hc, hb, hd, hd'⟩
termination_by T.depth v
decreasing_by exact T.top_down hn

/-- The projection lemma. The top of the returned chain is outside the
component while the representative itself is inside. -/
theorem project {C : V → Prop} {g : ℝ} {b : V → ℝ} (h : MergeLabels C x g b)
    (hx : C x) (hr : ¬ C T.root) :
    ∃ v, C v ∧ ¬ C (T.top v) ∧ dist x v ≤ T.attachment v ∧
      g ≤ dist x (T.top v) ∧ dist x (T.top v) ≤ T.chord (T.owner v) := by
  obtain ⟨v, hv, ht, _, hd, hc⟩ := T.search C hr x x hx (T.below_self x)
    (by rw [dist_self]; exact T.attachment_nonneg x)
  exact ⟨v, hv, ht, hd, (h.exterior _ ht).1, hc⟩

/-- A direct specialization to either endpoint of an accepted edge. -/
theorem project_accepted {rank : V → V → ℕ} (ho : LegalOrder rank) (ha : Accepted rank x y)
    (hr : ¬ Before rank (rank x y) x T.root) :
    ∃ b v, MergeLabels (Before rank (rank x y) x) x (dist x y) b ∧
      Before rank (rank x y) x v ∧ ¬ Before rank (rank x y) x (T.top v) ∧
      dist x v ≤ T.attachment v ∧ dist x y ≤ dist x (T.top v) ∧
      dist x (T.top v) ≤ T.chord (T.owner v) := by
  obtain ⟨b, h⟩ := exists_mergeLabels ho ha
  obtain ⟨v, hv⟩ := T.project h (Before.refl _ _ _) hr
  exact ⟨b, v, h, hv⟩

/-! ## The costs of the comparison chains -/

def weight (v : V) : ℝ := dist (T.parent v) v

def edges (h : V) : Finset V := T.sites.filter (fun i => T.owner i = h)

def length (h : V) : ℝ := ∑ i ∈ T.edges h, T.weight i

def M : ℝ := ∑ i ∈ T.sites, T.weight i
def A : ℝ := ∑ h ∈ T.heads, T.weight h
def B : ℝ := ∑ h ∈ T.heads, T.chord h
def attachments : ℝ := ∑ v ∈ T.sites, T.attachment v

omit [PseudoMetricSpace V] in
theorem mem_sites : x ∈ T.sites ↔ x ≠ T.root := by
  simp [sites]

theorem mem_heads : x ∈ T.heads ↔ T.IsHead x := by
  simp [heads]

theorem mem_edges : x ∈ T.edges y ↔ x ≠ T.root ∧ T.owner x = y := by
  simp [edges, T.mem_sites]

theorem length_sum : ∑ h ∈ T.heads, T.length h = T.M := by
  have hmaps : ∀ i ∈ T.sites, T.owner i ∈ T.heads := fun i hi =>
    T.mem_heads.mpr (T.owner_spec i (T.mem_sites.mp hi)).1
  exact Finset.sum_fiberwise_of_maps_to (g := T.owner) hmaps T.weight

def segment (v : V) : Finset V :=
  (T.edges (T.owner v)).filter (fun i => T.depth i ≤ T.depth v)

private theorem segment_mem (hx : x ≠ T.root) : x ∈ T.segment x :=
  Finset.mem_filter.mpr ⟨T.mem_edges.mpr ⟨hx, rfl⟩, le_rfl⟩

/-- The triangle inequality along a chain prefix, with each edge used once. -/
theorem prefix_bound (v : V) (hv : v ≠ T.root) :
    dist (T.top v) v ≤ ∑ i ∈ T.segment v, T.weight i := by
  by_cases hh : T.owner v = v
  · rw [top, hh]
    exact Finset.single_le_sum (f := T.weight) (fun _ _ => dist_nonneg) (T.segment_mem hv)
  have he := T.owner_parent hv hh
  have hp : T.parent v ≠ T.root := by
    intro hr
    rw [hr, T.owner_root] at he
    exact (T.owner_spec v hv).1.1 he.symm
  have htop : T.top (T.parent v) = T.top v := congrArg T.parent he
  have hne : v ∉ T.segment (T.parent v) :=
    fun h => (not_le_of_gt (T.down hv)) (Finset.mem_filter.mp h).2
  have hsub : insert v (T.segment (T.parent v)) ⊆ T.segment v := by
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · subst i
      exact T.segment_mem hv
    obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp h
    rw [he] at hmem
    exact Finset.mem_filter.mpr ⟨hmem, hle.trans (T.down hv).le⟩
  have hrec := prefix_bound (T.parent v) hp
  rw [htop] at hrec
  calc
    dist (T.top v) v ≤ dist (T.top v) (T.parent v) + T.weight v := dist_triangle _ _ _
    _ ≤ (∑ i ∈ T.segment (T.parent v), T.weight i) + T.weight v := add_le_add_right hrec _
    _ = ∑ i ∈ insert v (T.segment (T.parent v)), T.weight i := by
      rw [Finset.sum_insert hne, add_comm]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => dist_nonneg)
termination_by T.depth v
decreasing_by exact T.down hv

theorem chord_le_length (hh : T.IsHead x) : T.chord x ≤ T.length x := by
  have ho := T.owner_tip hh
  have hn : T.tip x ≠ T.root := by
    intro h
    rw [h, T.owner_root] at ho
    exact hh.1 ho.symm
  have hp := T.prefix_bound (T.tip x) hn
  unfold top segment at hp
  rw [ho] at hp
  exact hp.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => dist_nonneg))

theorem B_le_M : T.B ≤ T.M := by
  rw [← T.length_sum]
  exact Finset.sum_le_sum fun _ hi => T.chord_le_length (T.mem_heads.mp hi)

theorem A_nonneg : 0 ≤ T.A := Finset.sum_nonneg fun _ _ => dist_nonneg

theorem attachment_sum : (∑ v, T.attachment v) ≤ T.B := by
  unfold B
  rw [← Finset.sum_fiberwise T.heads T.parent T.chord]
  apply Finset.sum_le_sum
  intro v _
  change T.attachment v ≤ ∑ h ∈ T.childHeads v, T.chord h
  rw [attachment]
  split
  · exact Finset.sup'_le _ _ fun i hi =>
      Finset.single_le_sum (f := T.chord) (fun _ _ => dist_nonneg) hi
  · exact Finset.sum_nonneg fun _ _ => dist_nonneg

/-- Starting at any vertex other than the root and repeatedly jumping
to a chain top eventually gives a chain starting at the root. -/
theorem root_radius (x : V) : dist T.root x ≤ T.attachment T.root := by
  by_cases hx : x = T.root
  · rw [hx, dist_self]
    exact T.attachment_nonneg T.root
  obtain ⟨v, hv, ht, _, _, hc⟩ := T.search (fun v => v ≠ T.root)
    (fun h => h rfl) x x hx (T.below_self _) (by rw [dist_self]; exact T.attachment_nonneg _)
  have he : T.top v = T.root := not_not.mp ht
  have hh : T.chord (T.owner v) ≤ T.attachment (T.top v) :=
    T.chord_le_attachment (T.owner_spec v hv).1
  rw [he, dist_comm] at hc
  rw [he] at hh
  exact hc.trans hh

/-- When the root is a diameter endpoint its omitted attachment pays
the full diameter, including the zero-diameter case. -/
theorem attachment_budget (t : V) :
    T.attachments ≤ T.B - dist T.root t := by
  have he : T.attachments + T.attachment T.root = ∑ v, T.attachment v :=
    Finset.sum_erase_add Finset.univ T.attachment (Finset.mem_univ _)
  exact le_sub_iff_add_le.mpr ((add_le_add_left (T.root_radius t) _).trans
    (he.le.trans T.attachment_sum))

theorem diameter_le_B (t : V) : dist T.root t ≤ T.B := by
  have hn : 0 ≤ T.attachments := Finset.sum_nonneg fun i _ => T.attachment_nonneg i
  exact sub_nonneg.mp (hn.trans (T.attachment_budget t))

/-! ## End weights at initialization -/

/-- Steps after the first on each chain. -/
def interior : Finset V := T.sites.filter (fun v => ¬ T.IsHead v)

def successors (v : V) : Finset V := T.interior.filter (fun i => T.parent i = v)

def bottoms (v : V) : Finset V := T.heads.filter (fun h => T.tip h = v)

/-- Each nonroot site contributes one incoming end. Its other end is either
the next step of the same chain or half the chord at the chain bottom. -/
def right (v : V) : ℝ :=
  (∑ i ∈ T.successors v, T.weight i) + ∑ h ∈ T.bottoms v, T.chord h / 2

def ends : ℝ := ∑ v ∈ T.sites, (T.weight v + T.right v)

theorem interior_parent (hi : x ∈ T.interior) : T.parent x ∈ T.sites ∧
    T.owner (T.parent x) = T.owner x := by
  obtain ⟨hx, hh⟩ := Finset.mem_filter.mp hi
  have hn := T.mem_sites.mp hx
  have he := T.owner_parent hn (fun e => hh ⟨hn, e⟩)
  refine ⟨T.mem_sites.mpr ?_, he⟩
  intro h
  rw [h, T.owner_root] at he
  exact (T.owner_spec x hn).1.1 he.symm

theorem tip_mem (h : x ∈ T.heads) : T.tip x ∈ T.sites := by
  have hh := T.mem_heads.mp h
  have he := T.owner_tip hh
  apply T.mem_sites.mpr
  intro ht
  rw [ht, T.owner_root] at he
  exact hh.1 he.symm

theorem interior_sum : (∑ i ∈ T.interior, T.weight i) = T.M - T.A := by
  have e : T.sites.filter T.IsHead = T.heads := by
    ext i
    rw [Finset.mem_filter, T.mem_sites, T.mem_heads]
    exact ⟨And.right, fun hh => ⟨hh.1, hh⟩⟩
  have h := Finset.sum_filter_add_sum_filter_not T.sites T.IsHead T.weight
  rw [e, add_comm] at h
  exact eq_sub_of_add_eq h

theorem end_sum : T.ends = 2 * T.M - T.A + T.B / 2 := by
  have hs : (∑ v ∈ T.sites, ∑ i ∈ T.successors v, T.weight i) = T.M - T.A :=
    (Finset.sum_fiberwise_of_maps_to (s := T.interior) (g := T.parent)
      (fun _ hi => (T.interior_parent hi).1) T.weight).trans T.interior_sum
  have hb : (∑ v ∈ T.sites, ∑ h ∈ T.bottoms v, T.chord h / 2) = T.B / 2 := by
    have hv := Finset.sum_fiberwise_of_maps_to (s := T.heads) (g := T.tip)
      (fun _ hi => T.tip_mem hi) (fun i => T.chord i / 2)
    refine hv.trans ?_
    simp only [B, div_eq_mul_inv, Finset.sum_mul]
  unfold ends right
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs, hb]
  change T.M + _ = _
  linarith

/-- Every term in the static part of the final budget is a consequence of
the tree construction. Only the dynamic shortening and retirement estimates
are needed as inputs. -/
theorem comparison_bounds (t : V) {shortening credit : ℝ}
    (hs : shortening ≤ T.M - T.B) (hr : T.B ≤ credit) :
    ComparisonBounds T.M (dist T.root t) T.A T.B T.ends T.attachments shortening credit :=
  ⟨T.A_nonneg, dist_nonneg, T.diameter_le_B t, T.B_le_M, T.end_sum.le,
    T.attachment_budget t, hs, hr⟩

end RootedTree

end OrdinalMST

end
