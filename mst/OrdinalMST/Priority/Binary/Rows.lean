import OrdinalMST.Priority.Binary.Join

/-! # The comparisons seen at a binary split -/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical
variable {V : Type*} [PseudoMetricSpace V] {A B : Finset V}
  {L : ℕ} {p : V → V → ℕ} {δ : ℝ}

namespace Join
variable {j : Join p L A B}
  (r : Realizes j.table p (A ∪ B) δ)
  (cl : Closed (A ∪ B))

include r in
theorem leftReal : Realizes j.f p A δ := r.restrict Finset.subset_union_left j.dl j.tl

include r in
theorem rightReal : Realizes j.g p B δ := r.restrict Finset.subset_union_right j.dr j.tr

include r cl in
theorem leftClosed : Closed A := by
  intro x y z hx hy hz hn
  have h := Finset.mem_union_left B hx
  have k := Finset.mem_union_left B hy
  by_cases l : z ∈ B
  · refine r.row h k (Finset.mem_union_right _ l) hn (j.ne hx l) (key_lt ?_)
    rw [j.dl hx hy,j.dc hx l,j.tl hx hy,j.tc hx l]
    have := j.left.diam hx hy
    have := j.ltag x y
    unfold cross badge; omega
  · exact cl h k (by simp [hz,l]) hn

include r cl in
theorem rightClosed : Closed B := by
  intro x y z hx hy hz hn
  have h := Finset.mem_union_right A hx
  have k := Finset.mem_union_right A hy
  by_cases l : z ∈ A
  · refine r.row h k (Finset.mem_union_left _ l) hn (j.ne l hx).symm (key_lt ?_)
    rw [j.dr hx hy,j.db l hx,j.tr hx hy,j.tb l hx]
    have := j.right.diam hx hy
    have := j.rtag x y
    unfold cross badge; omega
  · exact cl h k (by simp [hz,l]) hn

include r in
theorem firstL {y} (hy : y ∈ B) (hn : y ≠ j.v) : dist j.u j.v < dist j.u y := by
  refine r.row (Finset.mem_union_left _ j.hu) (Finset.mem_union_right _ j.hv)
    (Finset.mem_union_right _ hy) (j.ne j.hu j.hv) (j.ne j.hu hy) (key_lt (.inr ?_))
  rw [j.dc j.hu j.hv, j.dc j.hu hy, j.tipL j.hv, j.tipL hy, j.tc j.hu j.hv, j.tc j.hu hy]
  simp only [badge, hn, and_false, and_self, if_true, if_false]
  exact ⟨trivial, by split_ifs <;> omega⟩

include r in
theorem firstR {x} (hx : x ∈ A) (hn : x ≠ j.u) : dist j.v j.u < dist j.v x := by
  refine r.row (Finset.mem_union_right _ j.hv) (Finset.mem_union_left _ j.hu)
    (Finset.mem_union_left _ hx) (j.ne j.hu j.hv).symm (j.ne hx j.hv).symm (key_lt (.inr ?_))
  rw [j.db j.hu j.hv, j.db hx j.hv, j.tipR j.hu, j.tipR hx, j.tb j.hu j.hv, j.tb hx j.hv]
  simp only [badge, hn, false_and, and_self, if_true, if_false]
  exact ⟨trivial, by split_ifs <;> omega⟩

include r in
theorem cheapL {y} (hy : y ∈ B) (hn : y ≠ j.b) : dist j.a j.b < dist j.a y := by
  refine r.row (Finset.mem_union_left _ j.ha.mem) (Finset.mem_union_right _ j.hb.mem)
    (Finset.mem_union_right _ hy) (j.ne j.ha.mem j.hb.mem) (j.ne j.ha.mem hy) (key_lt ?_)
  rw [j.cheap, j.dc j.ha.mem hy, j.tc j.ha.mem j.hb.mem, j.tc j.ha.mem hy]
  simp only [cross, badge, j.ha.ne.symm, hn, false_and, and_false, and_self,
    if_true, if_false, true_or]
  omega

/- Except for uv, each crossing xy with x ≠ a follows ay at y. -/
include r in
theorem cheapR {x y} (hx : x ∈ A) (hy : y ∈ B) (hn : x ≠ j.a)
    (he : ¬(x = j.u ∧ y = j.v)) : dist y j.a < dist y x := by
  refine r.row (Finset.mem_union_right _ hy) (Finset.mem_union_left _ j.ha.mem)
    (Finset.mem_union_left _ hx) (j.ne j.ha.mem hy).symm (j.ne hx hy).symm (key_lt ?_)
  rw [j.db j.ha.mem hy, j.db hx hy, j.tb j.ha.mem hy, j.tb hx hy]
  simp only [cross,j.left.zero j.ha.mem,badge,j.ha.ne.symm,he,hn,false_and,false_or,true_or,
    if_true,if_false]
  by_cases h : y = j.b <;> simp [h] <;> omega

end Join
end OrdinalMST.Priority
end
