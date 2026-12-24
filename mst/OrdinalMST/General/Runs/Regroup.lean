import OrdinalMST.General.Runs.FinishList

/-!
# Finding and joining the maximal surviving runs

Each fusion uses disjoint packets and produces exactly their union.
When there is no pair left, the exterior tests follow without any
further choice of chain order.
-/

noncomputable section
namespace OrdinalMST.RootedTree.ChainKit

open Packet
variable {V : Type*} [PseudoMetricSpace V] [Fintype V]
  {T : RootedTree V} (K : T.ChainKit) {ps qs : List (Packet V)} {C D : V → Prop}

theorem reduce {ps : List (Packet V)} (shape : K.Shape C ps)
    (cover : ∀ v, covers ps v ↔ C v ∧ ¬ C (T.top v)) :
    ∃ rs, Repack ps rs ∧ (∀ p ∈ rs, T.Sound C p) ∧ K.Shape C rs := by
  by_cases h : ∃ p ∈ ps, ∃ q ∈ ps, Touch T p q
  · obtain ⟨p,hp,q,hq,eq,own⟩ := h
    have gp := shape.1 p hp
    have gq := shape.1 q hq
    have ne : p ≠ q := by
      intro he
      subst q
      exact K.prevOut gp (eq ▸ K.lastOwn gp)
    obtain ⟨ds,perm⟩ := extract_pair hp hq ne
    obtain ⟨z,gz,members,join⟩ := K.fuse gp gq eq own
    have rep : Repack ps (z :: ds) := .seq (.perm perm) (join ds)
    have sh : K.Shape C (z :: ds) := by
      constructor
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hm
        · exact gz
        · exact shape.1 _ (perm.mem_iff.mpr
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)))
      · have pp := (perm.pairwise_iff separate_symm).mp shape.2
        obtain ⟨pd,hrest⟩ := List.pairwise_cons.mp pp
        obtain ⟨qd,hd⟩ := List.pairwise_cons.mp hrest
        refine List.pairwise_cons.mpr ⟨?_,hd⟩
        intro w hw v hv
        exact ((members v).mp hv).elim (pd w (List.mem_cons_of_mem _ hw) v) (qd w hw v)
    have cv := fun v => (rep.sites v).symm.trans (cover v)
    obtain ⟨rs,more,hs,ok⟩ := reduce sh cv
    exact ⟨rs, .seq rep more, hs, ok⟩
  · have stop : ∀ p ∈ ps, ∀ q ∈ ps, ¬ Touch T p q :=
      fun p hp q hq ht => h ⟨p,hp,q,hq,ht⟩
    obtain ⟨rs,rep,hg,sep⟩ := finish_list
      (fun p => K.good p ∧ T.Sound C p) shape.2 (by
        intro p hp
        obtain ⟨z,gz,sz,he,tr⟩ := K.finish (shape.1 p hp)
          (K.left_out shape cover stop p hp) (K.right_out shape cover stop p hp)
        exact ⟨z,⟨gz,sz⟩,he,tr⟩)
    exact ⟨rs,rep,fun p hp => (hg p hp).2,fun p hp => (hg p hp).1,sep⟩
termination_by ps.length
decreasing_by
  rw [perm.length_eq]
  simp

theorem keep_shape (a : T.Packed K.Shape C ps) (b : T.Packed K.Shape D qs)
    (sep : ∀ i, C i → ¬ D i) :
    K.Shape (fun i => C i ∨ D i) (keep (fun i => C i ∨ D i) (ps ++ qs)) := by
  have hw : (ps ++ qs).Pairwise separate := by
    refine List.pairwise_append.mpr ⟨a.shape.2,b.shape.2,?_⟩
    intro p hp q hq v hv hv'
    exact sep v ((a.exactSites v).mp ⟨p,hp,hv⟩).1 ((b.exactSites v).mp ⟨q,hq,hv'⟩).1
  refine ⟨?_,hw.filter _⟩
  intro p hp
  rcases List.mem_append.mp (List.mem_filter.mp hp).1 with h | h
  · exact a.shape.1 _ h
  · exact b.shape.1 _ h

def assembly : T.Assembly where
  shape := K.Shape
  initial v := by
    by_cases h : v = T.root
    · simp [Shape,startList,h]
    · simp [Shape,startList,h,K.first v h]
  regroup := by
    intro C D ps qs a b sep
    exact K.reduce (K.keep_shape a b sep) (a.keep_iff b)

end OrdinalMST.RootedTree.ChainKit
end
