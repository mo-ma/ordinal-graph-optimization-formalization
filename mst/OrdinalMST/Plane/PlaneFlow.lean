import OrdinalMST.Plane.PlaneBound

/-! # Coordinates on faces from currents

One current follows a path in S joining the two extreme sites. Each
other nonzero current follows one chord and returns in S.
-/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical

variable {V I : Type*}

def Flux (E : Finset I) (l r : I → V) (j : I → ℝ) (a b : V) (d : ℝ) :=
  ∀ q : V → ℝ, (∑ e ∈ E, j e * (q (r e) - q (l e))) = d * (q b - q a)

def Oriented (E : Finset (V × V)) (l r : V × V → V) : Prop :=
  ∀ e ∈ E, (l e = e.1 ∧ r e = e.2) ∨ (l e = e.2 ∧ r e = e.1)

def Faces (E : Finset (V × V)) (a b : V) : Prop :=
  ∀ (J : V × V → Option (V × V) → ℝ) (D : Option (V × V) → ℝ),
    (∀ i, Flux E Prod.fst Prod.snd (fun e => J e i) a b (D i)) →
    ∃ L : V × V → Option (V × V) → ℝ, Balance E L (fun e => L e + J e) 0 D a b

theorem flow_path (s : List (V × V)) {x y : V} (h : EdgesReach s x y) :
    ∃ j : V × V → ℝ, Flux s.toFinset Prod.fst Prod.snd j x y 1 := by
  induction h with
  | refl => exact ⟨fun _ => 0, fun q => by simp⟩
  | @tail u v _ h ih =>
    obtain ⟨j,hj⟩ := ih
    rcases h with h|h
    · refine ⟨fun e => j e + if e = (u,v) then 1 else 0, fun q => ?_⟩
      simp only [add_mul, Finset.sum_add_distrib, hj q, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', if_pos (List.mem_toFinset.mpr h)]
      ring
    · refine ⟨fun e => j e - if e = (v,u) then 1 else 0, fun q => ?_⟩
      simp only [sub_mul, Finset.sum_sub_distrib, hj q, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', if_pos (List.mem_toFinset.mpr h)]
      ring

variable [PseudoMetricSpace V] (σ : Scan V) {s : List (V × V)}

theorem currents (hs : ∀ i j, EdgesReach s i j) (a b : V) :
    ∃ J : V × V → Option (V × V) → ℝ,
      (∀ i, Flux (edges σ s.toFinset) Prod.fst Prod.snd (fun e => J e i) a b
        (if i = none then 1 else 0)) ∧
      ∀ e ∈ chords σ s.toFinset, ∀ i, J e i = if i = some e then 1 else 0 := by
  choose path hp using fun x y => flow_path s (hs x y)
  let S := s.toFinset
  let C := chords σ S
  let loop : Option (V × V) → V × V → ℝ
    | none => path a b
    | some e => if e ∈ C then path e.2 e.1 else fun _ => 0
  let J (e : V × V) (i : Option (V × V)) :=
    if e ∈ C then (if i = some e then (1 : ℝ) else 0) else loop i e
  have cj : ∀ e ∈ C, ∀ i, J e i = if i = some e then 1 else 0 :=
    fun _ h _ => if_pos h
  refine ⟨J, ?_, cj⟩
  intro i q
  have tree : (∑ e ∈ S, J e i * (q e.2 - q e.1)) =
      ∑ e ∈ S, loop i e * (q e.2 - q e.1) := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hn : e ∉ C := Finset.disjoint_left.mp (apart σ S) he
    simp only [J, if_neg hn]
  have rest : (∑ e ∈ C, J e i * (q e.2 - q e.1)) =
      ∑ e ∈ C, if i = some e then q e.2 - q e.1 else 0 := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [cj e he i, ite_mul, one_mul, zero_mul]
  rw [edges, Finset.sum_union (apart σ s.toFinset), tree, rest]
  cases i with
  | none =>
    simp only [loop, S, hp a b q, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, add_zero]
  | some f =>
    by_cases hf : f ∈ C
    · simp only [loop, if_pos hf, S, hp f.2 f.1 q, Option.some.injEq, Finset.sum_ite_eq,
        reduceCtorEq, ↓reduceIte]
      ring
    · simp [loop, hf]

theorem bound_of_faces (hs : IsSpanningTree s) (a b : V)
    (hf : Faces (edges σ s.toFinset) a b) :
    edgeCost σ.output ≤ 3 * edgeCost s - 2 * dist a b := by
  obtain ⟨J,hJ,hc⟩ := currents σ hs.connected a b
  let D := fun i : Option (V × V) => if i = none then (1 : ℝ) else 0
  obtain ⟨L,hL⟩ := hf J D hJ
  have split : SplitCuts L (fun e => L e + J e) (chords σ s.toFinset) := by
    intro e he
    refine ⟨fun z => z (some e), ?_, ?_⟩
    · simp [hc e he]
    · intro d hd hne
      simp [hc d hd, Ne.symm hne]
  rw [show edgeCost s = ∑ e ∈ s.toFinset, w e from (List.sum_toFinset w hs.nodup).symm]
  exact side_bound σ s.toFinset L _ split 0 D (fun z => z none) (by simp [D])
    (fun e he => by simp [hc e he]) a b hL

end OrdinalMST.Plane
end
