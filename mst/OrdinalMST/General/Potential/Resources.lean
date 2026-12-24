import OrdinalMST.General.Potential.Trace

/-!
# Local accounting for shortening and retirement

Include the left incident comparison edge in the span of a live
piece. The span dominates the increase in distance from the chain
top. This difference is nonnegative, is additive across joins, and
decreases by exactly the amount of a shortening. It can be discarded
at retirement. A second quantity tracks the virtual end of each chain.
-/

namespace OrdinalMST

noncomputable section

variable {V : Type*} [PseudoMetricSpace V]

/-- The point before the run and its last site are the two ends.
A bottom piece carries the virtual right end of the chain. -/
structure Piece (V : Type*) [PseudoMetricSpace V] where
  top : V
  prev : V
  last : V
  span : ℝ
  covers : dist prev last ≤ span
  bottom : Bool

namespace Piece

def slack (p : Piece V) : ℝ :=
  p.span - (dist p.top p.last - dist p.top p.prev)

def mark (p : Piece V) : ℝ :=
  if p.bottom then dist p.top p.last else 0

theorem nonneg (p : Piece V) : 0 ≤ p.slack := by
  unfold slack
  linarith only [p.covers, dist_triangle p.top p.prev p.last]

def shorten (p : Piece V) (δ : ℝ) (cover : dist p.prev p.last ≤ p.span - δ) :
    Piece V := { p with span := p.span - δ, covers := cover }

def join (p q : Piece V) (touch : p.last = q.prev) : Piece V where
  top := p.top
  prev := p.prev
  last := q.last
  span := p.span + q.span
  bottom := q.bottom
  covers := by
    apply (dist_triangle _ p.last _).trans
    exact add_le_add p.covers (touch.symm ▸ q.covers : dist p.last q.last ≤ q.span)

theorem slack_join {p q : Piece V} (touch : p.last = q.prev) (same : p.top = q.top) :
    (p.join q touch).slack = p.slack + q.slack := by
  simp only [slack, join, same, touch]
  ring

theorem mark_join {p q : Piece V} (touch : p.last = q.prev)
    (same : p.top = q.top) (interior : p.bottom = false) :
    (p.join q touch).mark = p.mark + q.mark := by
  simp [mark, join, same, interior]

end Piece

def slackSum (ps : List (Piece V)) := (ps.map Piece.slack).sum
def markSum (ps : List (Piece V)) := (ps.map Piece.mark).sum

/-- Forgetting Kruskal component names leaves this list of pieces.
A Kruskal merge alone leaves the list unchanged. -/
inductive Flow : List (Piece V) → List (Piece V) → ℝ → ℝ → Prop where
  | perm {ps qs : List (Piece V)} (h : ps.Perm qs) : Flow ps qs 0 0
  | shorten {p : Piece V} {ps : List (Piece V)} {δ : ℝ}
      (cover : dist p.prev p.last ≤ p.span - δ) :
      Flow (p :: ps) (p.shorten δ cover :: ps) δ 0
  | join {p q : Piece V} {ps : List (Piece V)}
      (touch : p.last = q.prev) (same : p.top = q.top) (interior : p.bottom = false) :
      Flow (p :: q :: ps) (p.join q touch :: ps) 0 0
  | retire {p : Piece V} {ps : List (Piece V)} :
      Flow (p :: ps) ps 0 p.mark
  | seq {ps qs rs : List (Piece V)} {d e b c : ℝ}
      (first : Flow ps qs d b) (second : Flow qs rs e c) :
      Flow ps rs (d+e) (b+c)

theorem Flow.bounds {ps qs : List (Piece V)} {d b : ℝ} (h : Flow ps qs d b) :
    d + slackSum qs ≤ slackSum ps ∧ b + markSum qs = markSum ps := by
  induction h with
  | perm h =>
    simpa [slackSum, markSum] using
      And.intro (h.map Piece.slack).sum_eq.ge (h.map Piece.mark).sum_eq.symm
  | @shorten p ps δ cover =>
    simp only [slackSum, markSum, List.map_cons, List.sum_cons, Piece.slack,
      Piece.mark, Piece.shorten, zero_add]
    exact ⟨by linarith, trivial⟩
  | join touch same interior =>
    simp only [slackSum, markSum, List.map_cons, List.sum_cons, zero_add,
      Piece.slack_join touch same, Piece.mark_join touch same interior, add_assoc]
    exact ⟨le_rfl, trivial⟩
  | @retire p ps =>
    simp [slackSum, markSum, p.nonneg]
  | seq _ _ ih ij =>
    constructor <;> linarith only [ih.1, ih.2, ij.1, ij.2]

theorem Flow.finish {ps : List (Piece V)} {d b : ℝ} (h : Flow ps [] d b) :
    d ≤ slackSum ps ∧ b = markSum ps := by
  simpa [slackSum, markSum] using h.bounds

end

end OrdinalMST
