import OrdinalMST.General.Runs.Local

/-!
# The initial and terminal component configurations

Singletons have no shortcut obligations. At the last merge, every
remaining occurrence can be retired. The only required relation is
that its current right weight covers its virtual bottom marker.
-/

namespace OrdinalMST.RootedTree

open Window
open scoped Classical

variable {V : Type*} [PseudoMetricSpace V] [Fintype V] (T : RootedTree V)

private def point (v : V) : Face V := ⟨0,fun _ => v,fun _ => 0,fun _ => 0⟩

omit [Fintype V] in
private theorem point_ordered (v : V) : Ordered (point v) := by
  constructor <;> simp [point]

omit [Fintype V] in
private theorem point_placed (v : V) : Placed (point v) v 0 0 := by
  constructor <;> simp [point]

omit [Fintype V] in
private theorem point_left {v a : V} {C : V → Prop} (ha : ¬ C a) :
    Exterior (point v) C v 0 (dist a v) a := by
  exact ⟨ha,by simp [point],by simp [point]⟩

omit [Fintype V] in
private theorem point_right {v a : V} {C : V → Prop} (ha : ¬ C a) :
    Exterior (point v).rev C v (-0) (dist v a) a := by
  exact ⟨ha,by simp [point,Face.rev,dist_comm a v],by simp [point, Face.rev,dist_comm a v]⟩

/-- A singleton can be reused as long as both of its actual exterior
neighbors are outside the component. -/
theorem single_witness {v : V} (hv : v ≠ T.root) {C : V → Prop}
    (hl : ¬ C (T.parent v))
    (hr : ∀ i, T.parent i = v → T.owner i = T.owner v → ¬ C i) :
    T.Witness C v (T.single v) := by
  refine ⟨[(v,0)],0,0,point v,∅,?_,by simp,point_ordered v,point_placed v,
    ⟨T.parent v,point_left hl⟩,?_,?_,by simp⟩
  · have hu := (T.single v).ht
    have e : (T.single v).E = 0 := rfl
    rw [e, zero_add] at hu
    have ha : area (point v).l (point v).r (point v).n = 0 := by simp [area,point]
    rw [ha, e]
    exact .start v (T.single v).left (T.single v).right (T.attachment_nonneg v) hu
  · change T.chord (T.owner v) / 2 ≤ T.right v ∨
      ∃ a, Exterior (point v).rev C v (-0) (T.right v) a
    by_cases ht : T.tip (T.owner v) = v
    · exact Or.inl (T.right_tip (T.mem_sites.mpr hv) ht).ge
    obtain ⟨i,hi,ho,hw⟩ := T.right_step (T.mem_sites.mpr hv) ht
    right
    refine ⟨i, ?_⟩
    rw [hw, weight, hi]
    exact point_right (hr i hi ho)
  · intro i j hij hj
    change j ≤ 0 at hj
    omega

theorem atom_cover (x v : V) (hv : (T.atom x).side v)
    (h : ¬ (T.atom x).side (T.top v)) :
    ∃ u ∈ (T.atom x).live, T.Witness (T.atom x).side v u := by
  change x = v at hv
  subst x
  change v ≠ T.top v at h
  have hn : v ≠ T.root := by
    intro e
    simp [e,top,T.owner_root,T.fixed] at h
  refine ⟨T.single v, by simp [atom,hn], T.single_witness hn ?_ ?_⟩
  · change v ≠ T.parent v
    intro e
    have lt := T.down hn
    rw [← e] at lt
    exact (lt_irrefl _) lt
  · intro i hi _ e
    change v = i at e
    subst i
    have lt := T.down hn
    rw [hi] at lt
    exact (lt_irrefl _) lt

theorem single_marker {v : V} (hv : v ≠ T.root) :
    (T.firstPiece v).mark ≤ 2 * (T.single v).R := by
  change (if decide (T.tip (T.owner v) = v) then dist (T.top v) v else 0) ≤ 2 * T.right v
  by_cases ht : T.tip (T.owner v) = v
  · rw [T.right_tip (T.mem_sites.mpr hv) ht]
    simp [ht, top, chord]
    linarith
  · have hr : 0 ≤ T.right v := (T.single v).right
    simp [ht, hr]

omit [Fintype V] in
/-- Matching virtual ends suffice to discharge the final component. -/
theorem retire_all (rank : V → V → ℕ) (P : V → V → List Run → Prop)
    {xs : List Run} {ps : List (Piece V)}
    (markers : List.Forall₂ (fun u p => p.mark ≤ 2 * u.R) xs ps) (root : Bool) :
    Trace rank P [⟨root,xs⟩] [⟨root,[]⟩] [] 0 (markSum ps) ∧
    Flow ps [] 0 (markSum ps) := by
  induction markers with
  | nil => exact ⟨.perm (List.Perm.refl _), .perm (List.Perm.refl _)⟩
  | @cons u p xs ps hm _ ih =>
    have left := Trace.seq (Trace.retire (u := u) (xs := xs) hm) ih.1
    have right := Flow.seq (Flow.retire (p := p) (ps := ps)) ih.2
    simpa [markSum] using And.intro left right

end OrdinalMST.RootedTree
