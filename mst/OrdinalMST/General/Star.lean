import OrdinalMST.Core.Scan

/-!
# Comparing an ordinal Kruskal scan to every star

A nonroot component reserves a spoke at least as long as every spoke
in that component. At a merge the incident comparison rule lets us
spend the smaller of the two reserved spokes. When the merged component
contains the root, the other component's spoke can be spent in full.
The argument applies simultaneously to all monotone nonnegative
transforms of edge lengths.
-/

namespace OrdinalMST.Scan

open scoped Classical

variable {V : Type*} [PseudoMetricSpace V] (σ : Scan V)

/-- Every site outside the root component can reach an unspent site
whose spoke is at least as long. The same witness may serve many sites. -/
private def Reserves (r : V) (C : V → V → Prop) (A : Finset V) : Prop :=
  ∀ x, C x r ∨ ∃ u ∈ A, C x u ∧ dist x r ≤ dist u r

private theorem payable {x y r : V} {A : Finset V} (acc : Accepted σ.rank x y)
    (reserve : Reserves r (Before σ.rank (σ.rank x y)) A) :
    Before σ.rank (σ.rank x y) x r ∨
      ∃ u ∈ A, Before σ.rank (σ.rank x y) x u ∧ dist x y ≤ dist u r := by
  rcases reserve x with hr | ⟨u,hu,hxu,hd⟩
  · exact Or.inl hr
  by_cases hr : Before σ.rank (σ.rank x y) x r
  · exact Or.inl hr
  have hne : x ≠ r := by
    rintro rfl
    exact hr (Before.refl _ _ _)
  have bound : dist x y ≤ dist x r := by
    by_contra hn
    exact hr (Relation.ReflTransGen.single (σ.legal.earlier hne acc.ne (not_le.mp hn)))
  exact Or.inr ⟨u,hu,hxu,bound.trans hd⟩

/-- Pick one unspent site whose spoke can be charged. In its new
component, either the root or a second unspent site supersedes it. -/
private theorem charge {x y r : V} {A : Finset V} (acc : Accepted σ.rank x y)
    (reserve : Reserves r (Before σ.rank (σ.rank x y)) A) :
    ∃ u ∈ A, dist x y ≤ dist u r ∧
      (Before σ.rank (σ.rank x y + 1) u r ∨
       ∃ v ∈ A, v ≠ u ∧ Before σ.rank (σ.rank x y + 1) u v ∧ dist u r ≤ dist v r) := by
  let p := σ.rank x y
  have join : Before σ.rank (p+1) x y := Relation.ReflTransGen.single (Nat.lt_succ_self p)
  have cross {i j : V} (hi : Before σ.rank p x i) (hj : Before σ.rank p y j) :
      Before σ.rank (p+1) i j :=
    ((hi.symm σ.legal).mono (Nat.le_succ p)).trans (join.trans (hj.mono (Nat.le_succ p)))
  have other : Before σ.rank (σ.rank x y) y r ∨
      ∃ v ∈ A, Before σ.rank (σ.rank x y) y v ∧ dist x y ≤ dist v r := by
    rw [σ.legal.symm x y, dist_comm x y]
    exact σ.payable (acc.symm σ.legal) (by rwa [σ.legal.symm y x])
  rcases σ.payable acc reserve with hr | ⟨u,hu,hxu,pu⟩
  · rcases other with hr' | ⟨v,hv,hyv,pv⟩
    · exact (acc.disjoint σ.legal hr hr').elim
    · exact ⟨v,hv,pv,Or.inl ((cross hr hyv).symm σ.legal)⟩
  · rcases other with hr' | ⟨v,hv,hyv,pv⟩
    · exact ⟨u,hu,pu,Or.inl (cross hxu hr')⟩
    have hne : v ≠ u := by
      rintro rfl
      exact acc.disjoint σ.legal hxu hyv
    rcases le_total (dist u r) (dist v r) with hd | hd
    · exact ⟨u,hu,pu,Or.inr ⟨v,hv,hne,cross hxu hyv,hd⟩⟩
    · exact ⟨v,hv,pv,Or.inr ⟨u,hu,hne.symm,(cross hxu hyv).symm σ.legal,hd⟩⟩

private theorem spend {x y r : V} {A : Finset V} (acc : Accepted σ.rank x y)
    (reserve : Reserves r (Before σ.rank (σ.rank x y)) A) :
    ∃ u ∈ A, dist x y ≤ dist u r ∧
      Reserves r (Before σ.rank (σ.rank x y + 1)) (A.erase u) := by
  obtain ⟨u,hu,hg,replacement⟩ := σ.charge acc reserve
  refine ⟨u,hu,hg,?_⟩
  intro i
  rcases reserve i with hr | ⟨w,hw,hiw,hd⟩
  · exact Or.inl (hr.mono (Nat.le_succ _))
  have hiw' := hiw.mono (Nat.le_succ _)
  by_cases he : w = u
  · subst w
    rcases replacement with hr | ⟨v,hv,hne,huv,hd'⟩
    · exact Or.inl (hiw'.trans hr)
    · exact Or.inr ⟨v, Finset.mem_erase.mpr ⟨hne,hv⟩, hiw'.trans huv, hd.trans hd'⟩
  · exact Or.inr ⟨w, Finset.mem_erase.mpr ⟨he,hw⟩, hiw',hd⟩

variable [Fintype V]

/-- The edge lengths of ordinal Kruskal are dominated by the spoke lengths
of every star, even after applying a monotone nonnegative transform. -/
theorem star_mono (r : V) (f : ℝ → ℝ) (hf : Monotone f) (hf₀ : 0 ≤ f 0) :
    (σ.output.map fun e => f (dist e.1 e.2)).sum ≤
      ∑ v ∈ Finset.univ.erase r, f (dist v r) := by
  let spoke := fun v => f (dist v r)
  let available := Finset.univ.erase r
  let Inv := fun (C : V → V → Prop) (es : List (V × V)) =>
    ∃ A : Finset V, Reserves r C A ∧
      (es.map fun e => f (dist e.1 e.2)).sum + ∑ v ∈ A, spoke v ≤ ∑ v ∈ available, spoke v
  have start : Inv Eq [] := by
    refine ⟨available, ?_, by simp⟩
    intro x
    by_cases hx : x = r
    · exact Or.inl hx
    · exact Or.inr ⟨x,Finset.mem_erase.mpr ⟨hx,Finset.mem_univ x⟩,rfl,le_rfl⟩
  have step {x y : V} {es : List (V × V)} (acc : Accepted σ.rank x y)
      (state : Inv (Before σ.rank (σ.rank x y)) es) :
      Inv (Before σ.rank (σ.rank x y + 1)) (es ++ [(x,y)]) := by
    obtain ⟨A,reserve,budget⟩ := state
    obtain ⟨u,hu,hg,reserve'⟩ := σ.spend acc reserve
    refine ⟨A.erase u,reserve',?_⟩
    have paid : f (dist x y) ≤ spoke u := hf hg
    have remove : (∑ v ∈ A.erase u, spoke v) + spoke u = ∑ v ∈ A, spoke v :=
      Finset.sum_erase_add _ _ hu
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil, add_zero]
    linarith only [budget,remove,paid]
  obtain ⟨A,_,bound⟩ := σ.fold_output Inv start step
  have ha : 0 ≤ ∑ v ∈ A, spoke v :=
    Finset.sum_nonneg (fun _ _ => hf₀.trans (hf dist_nonneg))
  exact (le_add_of_nonneg_right ha).trans bound

/-- Unconditional comparison with any star in a finite pseudometric. -/
theorem star_bound (r : V) : edgeCost σ.output ≤ ∑ v, dist v r := by
  have h := σ.star_mono r id monotone_id le_rfl
  have hs := Finset.sum_erase_add Finset.univ (fun v => dist v r) (Finset.mem_univ r)
  simp only [dist_self,add_zero] at hs
  rw [← hs]
  exact h

end OrdinalMST.Scan
