import OrdinalMST.Plane.PlaneFlow

/-! # The relative neighborhood condition on both trees -/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical
variable {V : Type*} {s : List (V × V)}

theorem simple (h : IsSpanningTree s) {e : V × V} (he : e ∈ s) :
    e.1 ≠ e.2 ∧ e.swap ∉ s := by
  have hn := h.bridges e he
  have ne : e.1 ≠ e.2 := fun eq => hn (by rw [eq]; exact .refl)
  refine ⟨ne, fun rev => hn (Relation.ReflTransGen.single (Or.inr ?_))⟩
  exact List.mem_filter.mpr ⟨rev,decide_eq_true (fun eq => ne (congrArg Prod.snd eq))⟩

variable [PseudoMetricSpace V]

def EmptyLens (x y : V) := ∀ z : V, dist x y ≤ dist x z ∨ dist x y ≤ dist y z

theorem scan_lens (σ : Scan V) {x y : V} (h : Accepted σ.rank x y) : EmptyLens x y := by
  intro z
  by_cases hx : Before σ.rank (σ.rank x y) x z
  · right
    rw [dist_comm x y]
    apply outside σ (h.symm σ.legal)
    rw [σ.legal.symm y x]
    exact h.disjoint σ.legal hx
  exact Or.inl (outside σ h hx)

theorem mst_lens (mst : IsMST s) {e : V × V} (he : e ∈ s) : EmptyLens e.1 e.2 := by
  intro z
  by_contra! bad
  let A := s.toFinset.erase e
  have he' := List.mem_toFinset.mpr he
  have keep (f : V × V) (hf : f ∈ s) (hne : f ≠ e) : f ∈ A :=
    Finset.mem_erase.mpr ⟨hne,List.mem_toFinset.mpr hf⟩
  have side : EdgesReach A.toList e.1 z ∨ EdgesReach A.toList e.2 z := by
    have path := mst.1.connected e.1 z
    clear bad
    induction path with
    | refl => exact Or.inl .refl
    | @tail i j _ h ih =>
      rcases h with h|h
      · by_cases eq : (i,j) = e
        · rw [← show j = e.2 from congrArg Prod.snd eq]
          exact Or.inr .refl
        · have p := step (Finset.mem_toList.mpr (keep _ h eq))
          exact ih.imp (fun q => q.trans p) (fun q => q.trans p)
      · by_cases eq : (j,i) = e
        · rw [← show j = e.1 from congrArg Prod.fst eq]
          exact Or.inl .refl
        · have p := back (step (Finset.mem_toList.mpr (keep _ h eq)))
          exact ih.imp (fun q => q.trans p) (fun q => q.trans p)
  have cheaper (f : V × V) (small : w f < w e) (join : EdgesReach (insert f A : Finset (V × V)).toList e.1 e.2) :
      False := by
    have bound := mst_min mst (insert f A) (fun i j => replace (fun d hd => by
      by_cases h : d = e
      · exact h.symm ▸ join
      · exact step (Finset.mem_toList.mpr (Finset.mem_insert_of_mem (keep d hd h))))
      (mst.1.connected i j))
    have cost : ∑ d ∈ A, w d + w e = edgeCost s :=
      (Finset.sum_erase_add _ _ he').trans (List.sum_toFinset w mst.1.nodup)
    by_cases hf : f ∈ A
    · rw [Finset.insert_eq_of_mem hf] at bound
      linarith only [bound,cost,small,w_nn f]
    · rw [Finset.sum_insert hf] at bound
      linarith only [bound,cost,small]
  have old (f : V × V) (i j : V) (p : EdgesReach A.toList i j) :
      EdgesReach (insert f A : Finset (V × V)).toList i j :=
    replace (fun _ h => step (Finset.mem_toList.mpr
      (Finset.mem_insert_of_mem (Finset.mem_toList.mp h)))) p
  rcases side with h|h
  · apply cheaper (e.2,z) bad.2
    exact (old _ _ _ h).trans (back (step (Finset.mem_toList.mpr (Finset.mem_insert_self _ _))))
  · apply cheaper (e.1,z) bad.1
    exact (step (Finset.mem_toList.mpr (Finset.mem_insert_self _ _))).trans (back (old _ _ _ h))

structure Clean (B : Finset (V × V)) : Prop where
  ne : ∀ e ∈ B, e.1 ≠ e.2
  unique : ∀ e ∈ B, e.swap ∉ B
  lens : ∀ e ∈ B, EmptyLens e.1 e.2

theorem clean (σ : Scan V) (mst : IsMST s) : Clean (edges σ s.toFinset) := by
  have cross {f : V × V} (hf : f ∈ chords σ s.toFinset) : f.swap ∉ s.toFinset := by
    intro hm
    have h := pay_ge σ s.toFinset hm (swap_join σ (e := f) (f := f)
      ⟨Relation.ReflTransGen.single (Nat.lt_succ_self _),chord_acc σ _ hf⟩)
    have eq : w f.swap = w f := dist_comm _ _
    have pos : 0 < gap σ s.toFinset f := (Finset.mem_filter.mp hf).2
    linarith [chord_gap σ _ hf]
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact (simple mst.1 (List.mem_toFinset.mp h)).1
    · exact (chord_acc σ _ h).ne
  · intro e he rev
    rcases Finset.mem_union.mp he with h|h <;> rcases Finset.mem_union.mp rev with k|k
    · exact (simple mst.1 (List.mem_toFinset.mp h)).2 (List.mem_toFinset.mp k)
    · exact cross k h
    · exact cross h k
    · exact (simple σ.spanning (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)).2
        (List.mem_toFinset.mp (Finset.mem_filter.mp k).1)
  · intro e he
    rcases Finset.mem_union.mp he with h|h
    · exact mst_lens mst (List.mem_toFinset.mp h)
    · exact scan_lens σ (chord_acc σ _ h)

end OrdinalMST.Plane
end
