import OrdinalMST.General.Chains.Paths
import OrdinalMST.General.Runs.Adjacent

/-!
# Locating a packet on a comparison chain

The represented occurrences fill a nonempty interval from a through b.
The predecessor i determines the comparison edge on the left. Shortcuts
may have deleted geometric search points, but every original occurrence
continues to belong to the interval.
-/

noncomputable section

namespace OrdinalMST.RootedTree

open Shortening

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]
  {T : RootedTree V} {head : V}

/-- The interval and all local data needed before exhaustion. -/
structure Path.Segment (P : T.Path head) where
  i : Fin (P.N + 1)
  a : Fin (P.N + 1)
  b : Fin (P.N + 1)
  step : a.val = i.val + 1
  order : a ≤ b
  xs : List (Fin (P.N + 1))
  interval : ∀ j, j ∈ xs ↔ a ≤ j ∧ j ≤ b
  H : ℝ
  state : Active P.site T.attachment xs a b (T.weight (P.site a)) (T.right (P.site b)) H
  left : state.geom.left a - state.geom.left i = T.weight (P.site a)
  right : ∀ j : Fin (P.N + 1), j.val = b.val + 1 →
    state.geom.right j - state.geom.left b = T.right (P.site b)

namespace Path.Segment

variable {P : T.Path head} (x : P.Segment)

theorem ile : x.i ≤ x.a := by
  have h := x.step
  omega

theorem pos : 0 < x.a := by
  change 0 < x.a.val
  have h := x.step
  omega

theorem last_pos : 0 < x.b := x.pos.trans_le x.order

theorem inRange : Active.InRange x.xs x.a x.b :=
  fun j hj => (x.interval j).mp hj

/-- The right end carries a retirement mark exactly at the chain tip. -/
def packet : Packet V :=
  x.state.packet x.i x.ile (T.parent head) (decide (x.b = Fin.last P.N))

end Path.Segment

/-- A fixed indexing of each chain permits comparing two intervals that
were built independently in different components. -/
def Aligned (T : RootedTree V) (paths : ∀ h, T.IsHead h → T.Path h) (p : Packet V) : Prop :=
  ∃ h, ∃ hh : T.IsHead h, ∃ x : (paths h hh).Segment, x.packet = p

end OrdinalMST.RootedTree

end
