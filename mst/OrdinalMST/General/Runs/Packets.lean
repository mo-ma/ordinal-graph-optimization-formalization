import OrdinalMST.General.Runs.Endpoints
import OrdinalMST.General.Runs.RunJoin

/-!
# Retirements and coverage of the surviving runs

A packet is a live run together with its geometric piece and the
original sites it represents. Retire by testing the chain top. For
the survivors, Regroup proves the geometric regrouping lemma.
-/

noncomputable section
namespace OrdinalMST
open scoped Classical

variable {V : Type*} [PseudoMetricSpace V]

structure Packet (V : Type*) [PseudoMetricSpace V] where
  run : Run
  piece : Piece V
  owns : V → Prop

namespace Packet

def keep (C : V → Prop) (ps : List (Packet V)) :=
  ps.filter fun p => decide (¬ C p.piece.top)

def covers (ps : List (Packet V)) (v : V) := ∃ p ∈ ps, p.owns v

theorem covers_append (ps qs : List (Packet V)) (v : V) :
    covers (ps ++ qs) v ↔ covers ps v ∨ covers qs v := by
  simp [covers, or_and_right, exists_or]

private theorem rot {α : Type*} (a : α) (xs ys : List α) :
    (xs ++ a :: ys).Perm (a :: (xs ++ ys)) := List.perm_middle

/-- Delete all runs whose chain top now lies in C. The same debit is
used on the two projections of the packet list. -/
theorem retire (C : V → Prop) (ps : List (Packet V))
    (marks : ∀ p ∈ ps, p.piece.mark ≤ 2 * p.run.R)
    (rank : V → V → ℕ) (P : V → V → List Run → Prop) (r : Bool) :
    ∃ b, Trace rank P [⟨r,ps.map run⟩] [⟨r,(keep C ps).map run⟩] [] 0 b ∧
      Flow (ps.map piece) ((keep C ps).map piece) 0 b := by
  suffices aux : ∀ (us : List Run) (fs : List (Piece V)),
      ∃ b, Trace rank P [⟨r,ps.map run ++ us⟩] [⟨r,(keep C ps).map run ++ us⟩] [] 0 b ∧
      Flow (ps.map piece ++ fs) ((keep C ps).map piece ++ fs) 0 b by
    simpa using aux [] []
  induction ps with
  | nil => exact fun _ _ => ⟨0,.perm (.refl _),.perm (.refl _)⟩
  | cons p ps ih =>
    intro us fs
    have recu := ih (fun q h => marks q (List.mem_cons_of_mem _ h))
    by_cases hc : C p.piece.top
    · obtain ⟨b,t,f⟩ := recu us fs
      have tr := Trace.seq (Trace.retire (u := p.run) (marks p List.mem_cons_self)) t
      have fl := Flow.seq (Flow.retire (p := p.piece)) f
      refine ⟨p.piece.mark + b, ?_⟩
      simpa [keep,hc] using And.intro tr fl
    · obtain ⟨b,t,f⟩ := recu (p.run :: us) (p.piece :: fs)
      have tr := ((Trace.runs (rot p.run (ps.map run) us).symm).seq t).seq
        (.runs (rot p.run ((keep C ps).map run) us))
      have fl := ((Flow.perm (rot p.piece (ps.map piece) fs).symm).seq f).seq
        (.perm (rot p.piece ((keep C ps).map piece) fs))
      refine ⟨b, ?_⟩
      simpa [keep,hc] using And.intro tr fl

/-- Permuting packets or combining adjacent runs. A combination can
include a complete sequence of internal shortenings, as in
Shortening.Active.join_exhaust. -/
inductive Repack : List (Packet V) → List (Packet V) → Prop where
  | perm {ps qs : List (Packet V)} (eq : ps.Perm qs) : Repack ps qs
  | step {a b z : Packet V} {ps : List (Packet V)} (d : ℝ)
      (sites : ∀ v, z.owns v ↔ a.owns v ∨ b.owns v)
      (edit : ∀ (rank : V → V → ℕ) (P : V → V → List Run → Prop) (r : Bool),
        Trace rank P [⟨r,a.run :: b.run :: ps.map run⟩]
          [⟨r,z.run :: ps.map run⟩] [] d 0)
      (span : Flow (a.piece :: b.piece :: ps.map piece)
        (z.piece :: ps.map piece) d 0) : Repack (a :: b :: ps) (z :: ps)
  | adjust {a z : Packet V} {ps : List (Packet V)} (d : ℝ)
      (sites : ∀ v, z.owns v ↔ a.owns v)
      (edit : ∀ (rank : V → V → ℕ) (P : V → V → List Run → Prop) (r : Bool),
        Trace rank P [⟨r,a.run :: ps.map run⟩]
          [⟨r,z.run :: ps.map run⟩] [] d 0)
      (span : Flow (a.piece :: ps.map piece) (z.piece :: ps.map piece) d 0) :
      Repack (a :: ps) (z :: ps)
  | seq {ps qs rs} (l : Repack ps qs) (r : Repack qs rs) : Repack ps rs

theorem Repack.sites {ps qs : List (Packet V)} (h : Repack ps qs) (v : V) :
    covers ps v ↔ covers qs v := by
  induction h with
  | perm eq => simp only [covers, eq.mem_iff]
  | adjust d he _ _ => simp [covers,he]
  | step d he _ _ => simp [covers,he,or_assoc]
  | seq _ _ ih ij => exact ih.trans ij

theorem Repack.traces {ps qs : List (Packet V)} (h : Repack ps qs)
    (rank : V → V → ℕ) (P : V → V → List Run → Prop) (r : Bool) :
    ∃ d, Trace rank P [⟨r,ps.map run⟩] [⟨r,qs.map run⟩] [] d 0 ∧
      Flow (ps.map piece) (qs.map piece) d 0 := by
  induction h with
  | perm eq => exact ⟨0,.runs (eq.map _), .perm (eq.map _)⟩
  | adjust d _ tr fl => exact ⟨d,tr rank P r,fl⟩
  | step d _ tr fl => exact ⟨d,tr rank P r,fl⟩
  | seq _ _ ih ij =>
    obtain ⟨d,tr,fl⟩ := ih
    obtain ⟨e,tr',fl'⟩ := ij
    exact ⟨d+e,by simpa using And.intro (tr.seq tr') (fl.seq fl')⟩

end Packet
end OrdinalMST
end
