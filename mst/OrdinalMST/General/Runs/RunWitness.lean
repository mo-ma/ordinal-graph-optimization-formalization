import OrdinalMST.General.Runs.Merges
import OrdinalMST.General.Runs.RunUpdates

/-!
# Occurrence witnesses for comparison-tree components

A live run has two descriptions. The longer list tracks every occurrence
for the attachment and width budgets, whereas the retained indices give
the geometric data for the window estimate.
-/

noncomputable section

namespace OrdinalMST.Shortening

variable {I V : Type*} [LinearOrder I] [PseudoMetricSpace V]
    {site : I → V} {s : State I} {xs : List I}
    {L R E H h : ℝ} {p : ℕ → I} {n : ℕ} {v : I} {C : V → Prop}

/-- A representative from the full list yields a price witness even when
it is no longer retained by the shortening routine. -/
theorem ValidRun.witness [Fintype V] {T : RootedTree V}
    (geom : ValidRun site s p n v L R (T.chord (T.owner (site v))) h C)
    (r : RunHistory T.attachment (s.occurrences site xs) L R
      (stripArea (s.left ∘ p) (s.right ∘ p) n) E H h)
    (hv : v ∈ xs) : T.Witness C (site v) r.toRun := by
  obtain ⟨cuts, exhausted, ord, placed, left, right, harea, registered⟩ := geom.windows
  refine ⟨s.occurrences site xs, s.left v, s.right v, face site s p n, cuts,
    ?_, List.mem_map.mpr ⟨v, hv, rfl⟩, ord, placed, left, right, registered, exhausted⟩
  change RunHistory T.attachment (s.occurrences site xs) L R
    (Window.area (s.left ∘ p) (s.right ∘ p) n) E H h
  rw [← harea]
  exact r

/-- On an eligible violation, update the full width list while compressing
the geometric list down to its surviving positions. -/
theorem Valid.compressed_history_step {c : Cut I} {att : V → ℝ}
    (hc : Valid site s c) (hs : Good site s)
    (hinj : Function.Injective site) (xs : List I)
    (p : ℕ → I) (m n k : ℕ) (ha : p m = c.a) (hb : p (m+n) = c.b)
    (hk : ∀ i ≤ m+n+k, s.kept (p i)) (hp : Monotone p)
    (r : RunHistory att (s.occurrences site xs) L R
      (stripArea (s.left ∘ p) (s.right ∘ p) (m+n+k)) E H h)
    (ht : threshold site s c.a c.b ≤ h) :
    ∃ t q, Compression (fun i => (s.shorten c).kept (p i)) (m+n+k) t q ∧
      ∃ z E', ∃ u : RunHistory att ((s.shorten c).occurrences site xs) L R
        (stripArea ((s.shorten c).left ∘ p ∘ q) ((s.shorten c).right ∘ p ∘ q) t) E' H z,
        r.toRun.Shortens u.toRun c.δ := by
  obtain ⟨t, q, hq, _⟩ := hc.compressed_area_growth hs p m n k ha hb hk hp
  refine ⟨t, q, hq, ?_⟩
  rw [hc.compression_eq hs p _ hk hp ha hb hq]
  exact hc.history_step hs hinj xs p m n k ha hb hk hp r ht

end OrdinalMST.Shortening
