import OrdinalMST.Priority.Binary.Rows

/-! # The expensive bridge must be accepted

These arguments are local to the block. They allow arbitrary interleaving
with other blocks in the actual scan.
-/
noncomputable section
namespace OrdinalMST.Priority
open scoped Classical
variable {V : Type*} [PseudoMetricSpace V] {A B : Finset V}
  {L : ℕ} {p : V → V → ℕ} {δ : ℝ} {σ : Scan V}

theorem ready_of_last {g : Table V} {u a v : V} {k : ℕ}
    (r : Realizes g p A δ) (hu : u ∈ A) (la : Last g p A L u a)
    (first : ∀ z, u ≠ z → dist u z < dist u v → z ∈ A)
    (done : σ.rank u a < k) : Ready σ.rank k u v := by
  intro z ne lt
  by_cases h : z = a
  · rwa [h]
  have hz := first z ne lt
  exact lt_trans (σ.legal.earlier ne la.ne (r.row hu hz la.mem ne la.ne (la.last hz ne h))) done

namespace Join
variable {j : Join p L A B}
  (r : Realizes j.table p (A ∪ B) δ)
  (cl : Closed (A ∪ B)) (run : Follows p σ)

include r cl run in
theorem forced : σ.rank j.u j.v < σ.rank j.a j.b := by
  have uv := j.ne j.hu j.hv
  have ab := j.ne j.ha.mem j.hb.mem
  rcases lt_trichotomy (σ.rank j.u j.v) (σ.rank j.a j.b) with h|h|h
  · exact h
  · rcases σ.distinct uv ab h with h|h
    · exact (j.ha.ne h.1).elim
    · exact (j.ne j.hu j.hb.mem h.1).elim
  exfalso
  apply j.wins.not_ge
  apply run ab uv h
  · apply ready_of_last (σ := σ) (leftReal r) j.hu j.ha
    · intro z ne lt
      by_cases hz : z ∈ A
      · exact hz
      by_cases hb : z ∈ B
      · by_cases he : z = j.v
        · exact (lt.ne (congrArg (dist j.u) he)).elim
        · exact (lt.not_ge (firstL r hb he).le).elim
      exact (lt.not_ge (cl (Finset.mem_union_left _ j.hu) (Finset.mem_union_right _ j.hv)
        (by simp [hz,hb]) uv).le).elim
    · rw [σ.legal.symm j.u j.a]
      exact σ.legal.earlier j.ha.ne.symm ab
        (leftClosed r cl j.ha.mem j.hu (j.out j.hb.mem) j.ha.ne.symm)
  · apply ready_of_last (σ := σ) (rightReal r) j.hv j.hb
    · intro z ne lt
      by_cases hz : z ∈ B
      · exact hz
      by_cases ha : z ∈ A
      · by_cases he : z = j.u
        · exact (lt.ne (congrArg (dist j.v) he)).elim
        · exact (lt.not_ge (firstR r ha he).le).elim
      exact (lt.not_ge (cl (Finset.mem_union_right _ j.hv) (Finset.mem_union_left _ j.hu)
        (by simp [hz,ha]) uv.symm).le).elim
    · rw [σ.legal.symm j.v j.b, σ.legal.symm j.a j.b]
      exact σ.legal.earlier j.hb.ne.symm ab.symm
        (rightClosed r cl j.hb.mem j.hv (Finset.disjoint_left.mp j.dis j.ha.mem) j.hb.ne.symm)

include r cl run in
theorem earliest {x y} (hx : x ∈ A) (hy : y ∈ B) :
    σ.rank j.u j.v ≤ σ.rank x y := by
  by_cases he : x = j.u ∧ y = j.v
  · rw [he.1,he.2]
  refine (forced r cl run).le.trans (le_trans (b := σ.rank j.a y) ?_ ?_)
  · by_cases h : y = j.b
    · rw [h]
    exact (σ.legal.earlier (j.ne j.ha.mem j.hb.mem) (j.ne j.ha.mem hy) (cheapL r hy h)).le
  · by_cases h : x = j.a
    · rw [h]
    rw [σ.legal.symm j.a y, σ.legal.symm x y]
    exact (σ.legal.earlier (j.ne j.ha.mem hy).symm (j.ne hx hy).symm (cheapR r hx hy h he)).le

include r cl run in
theorem accepted : Accepted σ.rank j.u j.v := by
  intro path
  have stay (z : V) (h : Before σ.rank (σ.rank j.u j.v) j.u z) : z ∈ A := by
    induction h with
    | refl => exact j.hu
    | @tail x y _ h ih =>
      by_contra hn
      by_cases hy : y ∈ B
      · exact h.not_ge (earliest r cl run ih hy)
      have ne : x ≠ y := fun e => hn (e ▸ ih)
      have lt := cl (z := y) (Finset.mem_union_left _ ih) (Finset.mem_union_right _ j.hv)
        (by simp [hn,hy]) (j.ne ih j.hv)
      exact h.not_ge ((earliest r cl run ih j.hv).trans
        (σ.legal.earlier (j.ne ih j.hv) ne lt).le)
  exact j.out j.hv (stay _ path)

end Join
end OrdinalMST.Priority
end
