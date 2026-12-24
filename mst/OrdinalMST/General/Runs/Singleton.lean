import OrdinalMST.General.Runs.Aligned

/-!
# Singleton segments and their incidence along the comparison tree

The initial coordinates are cumulative metric lengths along the path.
A segment owns precisely the vertices on an interval of positive indices,
so an incoming or outgoing comparison edge identifies its boundary unless
both ends belong to the segment.
-/

noncomputable section
namespace OrdinalMST.RootedTree

open Shortening
open scoped Classical

variable {V : Type*} [PseudoMetricSpace V] [Fintype V] {T : RootedTree V}

namespace Path

variable {h : V} (P : T.Path h)

/-- Extend the finite path constantly past its last position. -/
private def walk (n : ℕ) : V := P.site ⟨min n P.N, by omega⟩

private theorem walk_val (i : Fin (P.N + 1)) : P.walk i.val = P.site i := by
  apply congrArg P.site
  exact Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))

private def base : State (Fin (P.N + 1)) := Shortening.initial P.walk Fin.val

private theorem base_good : Good P.site P.base := by
  have h := initial_good P.walk (index := @Fin.val (P.N + 1)) (fun _ _ hij => hij)
  have he : P.walk ∘ (@Fin.val (P.N + 1)) = P.site := funext P.walk_val
  rw [he] at h
  exact h

private theorem base_step {i j : Fin (P.N + 1)} (ij : j.val = i.val + 1) :
    P.base.left j - P.base.left i = T.weight (P.site j) := by
  have he : coord P.walk j.val =
      coord P.walk i.val + dist (P.walk i.val) (P.walk j.val) := by
    rw [ij]
    exact Finset.sum_range_succ _ _
  change coord P.walk j.val - coord P.walk i.val = dist (T.parent (P.site j)) _
  rw [he, P.walk_val, P.walk_val, P.parent ij, add_sub_cancel_left]

private def one (a : Fin (P.N + 1)) :
    Active P.site T.attachment [a] a a (T.weight (P.site a)) (T.right (P.site a))
      (T.attachment (P.site a)) :=
  Active.singleton T a P.base_good trivial (sub_self _)

omit [Fintype V] in
private theorem piece_match {p q : Piece V} (h₁ : p.top = q.top)
    (h₂ : p.prev = q.prev) (h₃ : p.last = q.last) (h₄ : p.span = q.span)
    (h₅ : p.bottom = q.bottom) : p = q := by
  cases p
  cases q
  simp_all

omit [Fintype V] in
private theorem packet_match {p q : Packet V} (h₁ : p.run = q.run)
    (h₂ : p.piece = q.piece) (h₃ : ∀ v, p.owns v ↔ q.owns v) : p = q := by
  have e : p.owns = q.owns := funext fun v => propext (h₃ v)
  cases p
  cases q
  simp_all

/-- A singleton run with its predecessor, chain top and bottom flag agrees
exactly with the initial packet of the comparison tree. -/
private theorem one_packet {i a : Fin (P.N + 1)} (step : a.val = i.val+1)
    (hi : i ≤ a) :
    (P.one a).packet i hi (T.parent h) (decide (a = Fin.last P.N)) = T.firstPacket (P.site a) := by
  have ha : 0 < a := by change (0 : ℕ) < a.val; omega
  refine packet_match rfl ?_ ?_
  · refine piece_match ?_ ?_ rfl ?_ ?_
    · exact congrArg T.parent (P.owned ha).2.symm
    · exact (P.parent step).symm
    · exact P.base_step step
    · change decide (a = Fin.last P.N) = decide (T.tip (T.owner (P.site a)) = P.site a)
      simp only [P.tip_iff ha]
  · intro v
    change (∃ j ∈ [a], P.site j = v) ↔ P.site a = v
    simp

private def singleSegment {i a : Fin (P.N + 1)} (step : a.val = i.val+1) : P.Segment where
  i := i
  a := a
  b := a
  step := step
  order := le_rfl
  xs := [a]
  interval j := by
    rw [List.mem_singleton]
    exact ⟨fun h => ⟨h.ge,h.le⟩,fun h => le_antisymm h.2 h.1⟩
  H := T.attachment (P.site a)
  state := P.one a
  left := P.base_step step
  right j hj := (P.base_step hj).trans (P.right_step (i := a) (by change (0 : ℕ) < a.val; omega) hj).symm

end Path

variable (T)

theorem first_aligned (paths : ∀ h, T.IsHead h → T.Path h) {v : V} (hv : v ≠ T.root) :
    T.Aligned paths (T.firstPacket v) := by
  let h := T.owner v
  have hh : T.IsHead h := (T.owner_spec v hv).1
  let P := paths h hh
  obtain ⟨a,ha,he⟩ := P.occurs hv rfl
  change (0 : ℕ) < a.val at ha
  let i : Fin (P.N + 1) := ⟨a.val-1, by omega⟩
  have step : a.val = i.val + 1 := by simp only [i]; omega
  refine ⟨h,hh,P.singleSegment step,?_⟩
  exact (P.one_packet step (by omega)).trans (congrArg T.firstPacket he)

namespace Aligned

variable {T} {paths : ∀ h, T.IsHead h → T.Path h} {p : Packet V} {v j : V}
    (hp : T.Aligned paths p)

include hp

theorem last_own : p.owns p.piece.last := by
  obtain ⟨h,hh,x,rfl⟩ := hp
  exact ⟨x.b,(x.interval _).mpr ⟨x.order,le_rfl⟩,rfl⟩

theorem prev_out : ¬ p.owns p.piece.prev := by
  obtain ⟨h,hh,x,rfl⟩ := hp
  rintro ⟨u,hu,e⟩
  have he : u = x.i := (paths h hh).inj e
  have hle := (x.inRange u hu).1
  have step := x.step
  omega

theorem top_of (hv : p.owns v) : T.top v = p.piece.top := by
  obtain ⟨h,hh,x,rfl⟩ := hp
  obtain ⟨u,hu,e⟩ := hv
  have he : (paths h hh).site u = v := e
  rw [← he, RootedTree.top, ((paths h hh).owned (x.pos.trans_le (x.inRange u hu).1)).2]
  rfl

theorem top_last : T.top p.piece.last = p.piece.top := hp.top_of hp.last_own

theorem owner_of (hv : p.owns v) : T.owner v = T.owner p.piece.last := by
  obtain ⟨h,hh,x,rfl⟩ := hp
  obtain ⟨u,hu,e⟩ := hv
  have he : (paths h hh).site u = v := e
  rw [← he]
  exact ((paths h hh).owned (x.pos.trans_le (x.inRange u hu).1)).2.trans
    ((paths h hh).owned x.last_pos).2.symm

theorem nonroot (hv : p.owns v) : v ≠ T.root := by
  obtain ⟨h,hh,x,rfl⟩ := hp
  obtain ⟨u,hu,e⟩ := hv
  have he : (paths h hh).site u = v := e
  rw [← he]
  exact ((paths h hh).owned (x.pos.trans_le (x.inRange u hu).1)).1

theorem first_own : ∃ v, p.owns v ∧ T.parent v = p.piece.prev := by
  obtain ⟨h,hh,x,rfl⟩ := hp
  exact ⟨(paths h hh).site x.a, ⟨x.a,(x.interval _).mpr ⟨le_rfl,x.order⟩,rfl⟩,
    (paths h hh).parent x.step⟩

theorem prev_of (hv : p.owns v) (hn : ¬ p.owns (T.parent v)) :
    p.piece.prev = T.parent v := by
  obtain ⟨h,hh,x,rfl⟩ := hp
  obtain ⟨u,hu,e⟩ := hv
  have he : (paths h hh).site u = v := e
  obtain ⟨hau,hub⟩ := x.inRange u hu
  have step := x.step
  by_cases hstart : u = x.a
  · rw [← he,hstart]
    exact ((paths h hh).parent x.step).symm
  let w : Fin ((paths h hh).N + 1) := ⟨u.val - 1, by omega⟩
  have hwv : w.val = u.val - 1 := rfl
  have hw : w ∈ x.xs := (x.interval _).mpr (by omega)
  apply False.elim
  apply hn
  refine ⟨w,hw,?_⟩
  rw [← he]
  exact ((paths h hh).parent (i := w) (j := u) (by simp only [w]; omega)).symm

theorem last_of (hv : p.owns v) (hj : j ≠ T.root)
    (hpar : T.parent j = v) (howner : T.owner j = T.owner v) (hn : ¬ p.owns j) :
    p.piece.last = v := by
  obtain ⟨h,hh,x,rfl⟩ := hp
  obtain ⟨u,hu,e⟩ := hv
  have he : (paths h hh).site u = v := e
  obtain ⟨hau,hub⟩ := x.inRange u hu
  have hhj : T.owner j = h := by
    rw [howner, ← he]
    exact ((paths h hh).owned (x.pos.trans_le hau)).2
  obtain ⟨k,hk,ek⟩ := (paths h hh).occurs hj hhj
  have ep := (paths h hh).pred hk
  rw [ek,hpar,← he] at ep
  have eu := (paths h hh).inj ep
  have hkn : k ∉ x.xs := fun hmem => hn ⟨k,hmem,ek⟩
  rw [x.interval] at hkn
  have uk : u.val = k.val - 1 := congrArg Fin.val eu
  change (0 : ℕ) < k.val at hk
  have ub : u = x.b := by omega
  rw [← he,ub]
  rfl

theorem after_out (hj : j ≠ T.root) (hpar : T.parent j = p.piece.last)
    (howner : T.owner j = T.owner p.piece.last) : ¬ p.owns j := by
  obtain ⟨h,hh,x,rfl⟩ := hp
  have hl := ((paths h hh).owned x.last_pos).2
  obtain ⟨k,hk,ek⟩ := (paths h hh).occurs hj (howner.trans hl)
  have ep := (paths h hh).pred hk
  rw [ek,hpar] at ep
  have ef : x.b.val = k.val - 1 := congrArg Fin.val ((paths h hh).inj ep)
  change (0 : ℕ) < k.val at hk
  rintro ⟨u,hu,e⟩
  have he : (paths h hh).site u = j := e
  have eu := (paths h hh).inj (he.trans ek.symm)
  have hub := (x.inRange u hu).2
  omega

end Aligned
end OrdinalMST.RootedTree
end
