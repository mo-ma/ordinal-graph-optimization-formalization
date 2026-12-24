import OrdinalMST.Core.Model

/-!
# The Kruskal output is a spanning tree

Reachability ignores how each pair is oriented in the scan. Each accepted
edge admits a cut that it crosses alone, even after later pairs are added.
Consequently deleting any one output edge disconnects its two endpoints.
-/

noncomputable section

namespace OrdinalMST

open scoped Classical

variable {V : Type*}

/-- Reachability using a list of edges in either direction. -/
def EdgesReach (es : List (V × V)) : V → V → Prop :=
  Relation.ReflTransGen (fun i j => (i,j) ∈ es ∨ (j,i) ∈ es)

/-- A connected edge list without repetitions in which every edge is a bridge. -/
structure IsSpanningTree (es : List (V × V)) : Prop where
  nodup : es.Nodup
  connected : ∀ i j, EdgesReach es i j
  bridges : ∀ e ∈ es, ¬ EdgesReach (es.filter fun f => decide (f ≠ e)) e.1 e.2

/-- A cut crossed by e and by no other edge of es. -/
def EdgeCut (es : List (V × V)) (e : V × V) : Prop :=
  ∃ P : V → Prop, P e.1 ∧ ¬ P e.2 ∧ ∀ f ∈ es, f ≠ e → (P f.1 ↔ P f.2)

variable {es : List (V × V)} {e a : V × V}

theorem EdgeCut.disconnects (h : EdgeCut es e) :
    ¬ EdgesReach (es.filter fun f => decide (f ≠ e)) e.1 e.2 := by
  obtain ⟨P, hp, hn, he⟩ := h
  intro path
  apply hn
  have step (i j : V) (hij : (i,j) ∈ es.filter (fun f => decide (f ≠ e))) : P i ↔ P j := by
    obtain ⟨hm, hd⟩ := List.mem_filter.mp hij
    exact he _ hm (of_decide_eq_true hd)
  have reach (z : V) (p : EdgesReach (es.filter fun f => decide (f ≠ e)) e.1 z) : P z := by
    induction p with
    | refl => exact hp
    | @tail i j _ edge ih =>
      rcases edge with h | h
      · exact (step i j h).mp ih
      · exact (step j i h).mpr ih
  exact reach _ path

/-- Extend an old cut to a newly attached component D. Both endpoints
of the old edge lie outside D, so the whole component may be placed on
the side of the endpoint already present. -/
private theorem EdgeCut.extend (cut : EdgeCut es e) (he : e ∈ es)
    (D : V → Prop) (hout : ¬ D e.1) (hold : ∀ f ∈ es, D f.1 ↔ D f.2)
    (cross : D a.1 ∧ ¬ D a.2 ∨ ¬ D a.1 ∧ D a.2) :
    EdgeCut (es ++ [a]) e := by
  obtain ⟨P, hp, hn, hP⟩ := cut
  have hout' : ¬ D e.2 := fun h => hout ((hold e he).mpr h)
  let target := if D a.1 then P a.2 else P a.1
  let Q := fun i => if D i then target else P i
  refine ⟨Q, by simpa [Q, hout] using hp, by simpa [Q, hout'] using hn, ?_⟩
  intro f hf hne
  rcases List.mem_append.mp hf with hm | hm
  · by_cases h : D f.1
    · simp only [Q, if_pos h, if_pos ((hold f hm).mp h)]
    · have h' : ¬ D f.2 := fun h' => h ((hold f hm).mpr h')
      simpa only [Q, if_neg h, if_neg h'] using hP f hm hne
  · have eq := List.mem_singleton.mp hm
    rw [eq]
    rcases cross with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [Q, target, h, h']

variable [PseudoMetricSpace V]

private theorem list_cuts {rank : V → V → ℕ} (ho : LegalOrder rank)
    (ord : es.Pairwise (fun a b => rank a.1 a.2 < rank b.1 b.2))
    (ha : ∀ a ∈ es, Accepted rank a.1 a.2) : ∀ e ∈ es, EdgeCut es e := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton xs a ih =>
    obtain ⟨hx, _, hpre⟩ := List.pairwise_append.mp ord
    have ha' := ha a (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
    have hxs := ih hx (fun f hf => ha f (List.mem_append.mpr (Or.inl hf)))
    let C := Before rank (rank a.1 a.2)
    have keep (x : V) (f : V × V) (hf : f ∈ xs) : C x f.1 ↔ C x f.2 := by
      have hlt := hpre f hf a (List.mem_singleton.mpr rfl)
      have hback : rank f.2 f.1 < rank a.1 a.2 := (ho.symm f.2 f.1).le.trans_lt hlt
      exact ⟨fun h => Before.tail h hlt, fun h => Before.tail h hback⟩
    intro e he
    rcases List.mem_append.mp he with hm | hm
    · by_cases h : C a.1 e.1
      · exact (hxs e hm).extend hm (C a.2) (ha'.disjoint ho h) (keep a.2)
          (Or.inr ⟨fun h' => ha' (Before.symm h' ho), Before.refl _ _ _⟩)
      · exact (hxs e hm).extend hm (C a.1) h (keep a.1)
          (Or.inl ⟨Before.refl _ _ _, ha'⟩)
    · rw [List.mem_singleton.mp hm]
      refine ⟨C a.1, Before.refl _ _ _, ha', ?_⟩
      intro f hf hne
      rcases List.mem_append.mp hf with hm' | hm'
      · exact keep a.1 f hm'
      · exact False.elim (hne (List.mem_singleton.mp hm'))

namespace Scan

variable (σ : Scan V)

theorem output_ordered :
    σ.output.Pairwise (fun e f => σ.rank e.1 e.2 < σ.rank f.1 f.2) :=
  σ.ordered.filter _

theorem output_nodup : σ.output.Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.Pairwise.imp _ σ.output_ordered
  intro a b h he
  subst b
  exact (lt_irrefl _) h

theorem accepted_mem {i j : V} (h : Accepted σ.rank i j) :
    (i,j) ∈ σ.output ∨ (j,i) ∈ σ.output := by
  rcases σ.full i j h.ne with hf | hf
  · exact Or.inl ((σ.mem_output _).mpr ⟨hf, accepted_iff_not_forestConnected.mp h⟩)
  · exact Or.inr ((σ.mem_output _).mpr
      ⟨hf, accepted_iff_not_forestConnected.mp (h.symm σ.legal)⟩)

theorem output_connected (i j : V) : EdgesReach σ.output i j := by
  have h : ForestConnected σ.rank (σ.rank i j + 1) i j :=
    forestConnected_of_lt (Nat.lt_succ_self _)
  exact Relation.ReflTransGen.mono (fun _ _ he => σ.accepted_mem he.2) h

theorem output_cuts : ∀ e ∈ σ.output, EdgeCut σ.output e :=
  list_cuts σ.legal σ.output_ordered fun e he =>
    accepted_iff_not_forestConnected.mpr ((σ.mem_output e).mp he).2

/-- The ordinal Kruskal algorithm produces a spanning tree, independently
of any geometric or amortized estimates on its cost. -/
theorem spanning : IsSpanningTree σ.output :=
  ⟨σ.output_nodup, σ.output_connected, fun e he => (σ.output_cuts e he).disconnects⟩

end Scan

end OrdinalMST

end
