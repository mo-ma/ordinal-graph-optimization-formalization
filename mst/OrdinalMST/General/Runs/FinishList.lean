import OrdinalMST.General.Runs.ChainKit

/-!
# Finishing independent packets

Finalize packets one by one after every possible adjacent pair has
been joined. Intermediate permutations leave the currently active
packet at the head, where the single-packet update applies. The proof
preserves pairwise disjointness of the sets of represented sites.
-/

namespace OrdinalMST.Packet

variable {V : Type*} [PseudoMetricSpace V] {ps : List (Packet V)}

private theorem finish_with_tail (ok : Packet V → Prop) (sep : ps.Pairwise separate)
    (each : ∀ p ∈ ps, ∃ z, ok z ∧ (∀ v, z.owns v ↔ p.owns v) ∧
      ∀ rest, Repack (p :: rest) (z :: rest)) :
    ∃ qs, (∀ rest, Repack (ps ++ rest) (qs ++ rest)) ∧
      (∀ q ∈ qs, ok q) ∧ qs.Pairwise separate := by
  induction ps with
  | nil => exact ⟨[], fun _ => .perm (.refl _), by simp⟩
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sep
    obtain ⟨z, good, owns, update⟩ := each p List.mem_cons_self
    obtain ⟨qs, trace, valid, disjoint⟩ :=
      ih tail (fun q hq => each q (List.mem_cons_of_mem _ hq))
    refine ⟨z :: qs, ?_, ?_, List.pairwise_cons.mpr ⟨?_, disjoint⟩⟩
    · intro rest
      simp only [List.cons_append]
      exact (update (ps ++ rest)).seq
        ((Repack.perm List.perm_middle.symm).seq
          ((trace (z :: rest)).seq (.perm List.perm_middle)))
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact good
      · exact valid q hq
    · intro q hq v hv hw
      have repacked : Repack ps qs := by simpa using trace []
      obtain ⟨p', hp', ho⟩ := (repacked.sites v).mpr ⟨q, hq, hw⟩
      exact head p' hp' v ((owns v).mp hv) ho

/-- Simultaneous finishing from independent updates of individual packets. -/
theorem finish_list (ok : Packet V → Prop) (sep : ps.Pairwise separate)
    (each : ∀ p ∈ ps, ∃ z, ok z ∧ (∀ v, z.owns v ↔ p.owns v) ∧
      ∀ rest, Repack (p :: rest) (z :: rest)) :
    ∃ qs, Repack ps qs ∧ (∀ q ∈ qs, ok q) ∧ qs.Pairwise separate := by
  obtain ⟨qs, h, hq⟩ := finish_with_tail ok sep each
  exact ⟨qs, by simpa using h [], hq⟩

end OrdinalMST.Packet
