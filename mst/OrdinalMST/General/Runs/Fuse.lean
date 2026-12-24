import OrdinalMST.General.Runs.Aligned

/-!
# Joining and finishing aligned packets

First merge every pair of consecutive intervals on a common comparison
chain. Exhaustion is deferred until the enlarged intervals have exterior
neighbors outside the combined component. This avoids applying the
price lemma at intermediate stages of an update.
-/

noncomputable section

namespace OrdinalMST

open Shortening

variable {V : Type*} [PseudoMetricSpace V] [Fintype V]

namespace Shortening.Active

variable {I : Type*} [LinearOrder I] {site : I → V} {att : V → ℝ}
    {xs : List I} {a b : I} {L L' R H : ℝ}

omit [Fintype V] in
private theorem switch_left (x : Active site att xs a b L R H) (eq : L = L') :
    ∃ y : Active site att xs a b L' R H,
      y.geom = x.geom ∧ y.run = x.run ∧
      ∀ i (hi : i ≤ a) j (hj : j ≤ a), i = j →
      ∀ q bot, y.piece i hi q bot = x.piece j hj q bot := by
  subst L'
  refine ⟨x, rfl, rfl, ?_⟩
  intro i hi j hj he q bot
  subst j
  rfl

end Shortening.Active

namespace RootedTree

variable {T : RootedTree V} {head : V} {P : T.Path head}
    {paths : ∀ h, T.IsHead h → T.Path h} {p q : Packet V} {C : V → Prop}

namespace Path.Segment

private theorem interval_append (x y : P.Segment) (hnext : y.a.val = x.b.val + 1)
    (j : Fin (P.N + 1)) :
    j ∈ x.xs ++ y.xs ↔ x.a ≤ j ∧ j ≤ y.b := by
  rw [List.mem_append, x.interval, y.interval]
  have hx := x.order
  have hy := y.order
  omega

/-- The two stored pieces can be joined after using the path to
identify the predecessor of the right piece with the left piece's end. -/
private theorem fuse_pair (x y : P.Segment) (touch : P.site x.b = P.site y.i) :
    ∃ z : P.Segment, (∀ v, z.packet.owns v ↔ x.packet.owns v ∨ y.packet.owns v) ∧
      (∀ rest, Packet.Repack (x.packet :: y.packet :: rest) (z.packet :: rest)) := by
  have ht := P.inj touch
  have hnext : y.a.val = x.b.val + 1 := by rw [ht]; exact y.step
  have hsep : x.b < y.a := by omega
  have hnb : x.b ≠ Fin.last P.N := by
    intro h
    have hval : x.b.val = P.N := congrArg Fin.val h
    omega
  have hprice := P.right_step x.last_pos hnext
  obtain ⟨y', hgeom, hrun, hpiece⟩ := Active.switch_left y.state hprice.symm
  have hd : dist (P.site x.b) (P.site y.a) = T.right (P.site x.b) := by
    rw [hprice, weight, P.parent hnext]
  have he : y'.geom.left y.a - y'.geom.left x.b = T.right (P.site x.b) := by
    rw [hgeom, hprice, ht]
    exact y.left
  obtain ⟨u, hu⟩ := Active.join_independent x.state y' x.inRange y.inRange
    hsep (fun j hj => by omega) hd he
  let z : P.Segment := {
    i := x.i
    a := x.a
    b := y.b
    step := x.step
    order := x.order.trans (hsep.le.trans y.order)
    xs := x.xs ++ y.xs
    interval := x.interval_append y hnext
    H := max x.H y.H
    state := u
    left := by rw [hu.left x.a le_rfl, hu.left x.i x.ile]; exact x.left
    right := by
      intro j hj
      rw [hu.right j (by omega), hgeom]
      exact y.right j hj }
  have own (v : V) : z.packet.owns v ↔ x.packet.owns v ∨ y.packet.owns v := by
    change (∃ j ∈ x.xs ++ y.xs, P.site j = v) ↔
      (∃ j ∈ x.xs, P.site j = v) ∨ (∃ j ∈ y.xs, P.site j = v)
    simp only [List.mem_append, or_and_right, exists_or]
  refine ⟨z, own, ?_⟩
  intro rest
  refine .step 0 own ?_ ?_
  · intro rank pred root
    have update := hu.update
    rw [hrun] at update
    exact .join update
  · have hf := Active.join_flow x.state y' u hsep.le x.i x.ile
      (T.parent head) (decide (y.b = Fin.last P.N)) (hu.spans x.i x.ile)
      (rest.map Packet.piece)
    rw [hpiece x.b hsep.le y.i y.ile ht] at hf
    have hx : x.packet.piece = x.state.piece x.i x.ile (T.parent head) false := by
      simp only [packet, Active.packet, decide_eq_false hnb]
    rw [hx]
    exact hf

end Path.Segment

/-- Adjacency and common chain ownership are sufficient for an aligned
join. The agreement of the two end weights follows from the path. -/
theorem Aligned.fuse (hp : T.Aligned paths p) (hq : T.Aligned paths q)
    (touch : p.piece.last = q.piece.prev) (owner : T.owner p.piece.last = T.owner q.piece.last) :
    ∃ z, T.Aligned paths z ∧ (∀ v, z.owns v ↔ p.owns v ∨ q.owns v) ∧
      (∀ rest, Packet.Repack (p :: q :: rest) (z :: rest)) := by
  obtain ⟨a, ha, x, rfl⟩ := hp
  obtain ⟨b, hb, y, rfl⟩ := hq
  change T.owner ((paths a ha).site x.b) = T.owner ((paths b hb).site y.b) at owner
  rw [((paths a ha).owned x.last_pos).2, ((paths b hb).owned y.last_pos).2] at owner
  subst b
  obtain ⟨z, sites, edit⟩ := x.fuse_pair y touch
  exact ⟨z.packet, ⟨a, ha, z, rfl⟩, sites, edit⟩

namespace Path.Segment

private theorem finish_right (x : P.Segment)
    (right : ∀ j, j ≠ T.root → T.parent j = P.site x.b →
      T.owner j = T.owner (P.site x.b) → ¬ C j)
    (v : Fin (P.N + 1)) (hv : v ∈ x.xs) :
    T.chord (T.owner (P.site v)) / 2 ≤ T.right (P.site x.b) ∨
      ∃ j, x.b ≤ j ∧ ¬ C (P.site j) ∧
        x.state.geom.right j - x.state.geom.left x.b = T.right (P.site x.b) := by
  have hvpos := x.pos.trans_le (x.inRange v hv).1
  by_cases hb : x.b = Fin.last P.N
  · left
    rw [(P.owned hvpos).2, hb, P.right_last]
  · have hlt : x.b.val < P.N := by
      have hne : x.b.val ≠ P.N := fun he => hb (Fin.ext he)
      omega
    let j : Fin (P.N+1) := ⟨x.b.val + 1, by omega⟩
    have hj : j.val = x.b.val + 1 := rfl
    have hpos : 0 < j := by
      change 0 < x.b.val + 1
      omega
    have hown := P.owned hpos
    exact Or.inr ⟨j, by omega, right _ hown.1 (P.parent hj)
      (hown.2.trans (P.owned x.last_pos).2.symm), x.right j hj⟩

private theorem mark_bound (x : P.Segment) :
    x.packet.piece.mark ≤ 2 * x.packet.run.R := by
  change (if decide (x.b = Fin.last P.N) then dist (T.parent head) (P.site x.b) else 0) ≤
    2 * T.right (P.site x.b)
  by_cases hb : x.b = Fin.last P.N
  · rw [if_pos (decide_eq_true hb), hb, P.right_last, ← P.zero, P.chord]
    linarith
  · rw [if_neg (fun h => hb (of_decide_eq_true h))]
    exact mul_nonneg (by norm_num) x.state.history.invariant.right

/-- On a maximal interval both exterior conditions can be read directly
from the ownership chain. A tip pays the right end with its virtual chord. -/
private theorem finish_one (x : P.Segment)
    (left : ¬ C (P.site x.i))
    (right : ∀ j, j ≠ T.root → T.parent j = P.site x.b →
      T.owner j = T.owner (P.site x.b) → ¬ C j) :
    ∃ z : P.Segment, T.Sound C z.packet ∧ (∀ v, z.packet.owns v ↔ x.packet.owns v) ∧
      (∀ rest, Packet.Repack (x.packet :: rest) (z.packet :: rest)) := by
  obtain ⟨u, cs, hr, _, witnesses⟩ := x.state.exhaust_with_witnesses
    P.inj x.inRange ⟨x.i, x.ile, left, x.left⟩ (x.finish_right right)
  let z : P.Segment := {
    i := x.i
    a := x.a
    b := x.b
    step := x.step
    order := x.order
    xs := x.xs
    interval := x.interval
    H := x.H
    state := u
    left := by rw [hr.left x.a le_rfl, hr.left x.i x.ile]; exact x.left
    right := by
      intro j hj
      rw [hr.right j (by omega)]
      exact x.right j hj }
  have owns : ∀ v, z.packet.owns v ↔ x.packet.owns v := fun _ => Iff.rfl
  refine ⟨z, ?_, owns, ?_⟩
  · refine ⟨?_, z.mark_bound, ?_, ?_⟩
    · exact ⟨P.site x.a, x.a, (x.interval x.a).mpr ⟨le_rfl,x.order⟩, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      have hpos := x.pos.trans_le (x.inRange v hv).1
      exact P.zero.symm.trans (P.top hpos).symm
    · rintro _ ⟨v, hv, rfl⟩
      exact witnesses v hv
  · intro rest
    exact .adjust (cs.map Shortening.Cut.δ).sum owns
      (fun rank pred root => hr.potential rank pred root _ [])
      (hr.flow x.i x.ile (T.parent head) (decide (x.b = Fin.last P.N)) _)

end Path.Segment

/-- Once no adjacent intervals remain, exhaust the packet without
changing its ownership. The result is sound in the new component C. -/
theorem Aligned.finish (hp : T.Aligned paths p) (left : ¬ C p.piece.prev)
    (right : ∀ j, j ≠ T.root → T.parent j = p.piece.last →
      T.owner j = T.owner p.piece.last → ¬ C j) :
    ∃ z, T.Aligned paths z ∧ T.Sound C z ∧ (∀ v, z.owns v ↔ p.owns v) ∧
      (∀ rest, Packet.Repack (p :: rest) (z :: rest)) := by
  obtain ⟨a, ha, x, rfl⟩ := hp
  obtain ⟨z, sound, owns, edit⟩ := x.finish_one left right
  exact ⟨z.packet, ⟨a, ha, z, rfl⟩, sound, owns, edit⟩

end RootedTree

end OrdinalMST

end
