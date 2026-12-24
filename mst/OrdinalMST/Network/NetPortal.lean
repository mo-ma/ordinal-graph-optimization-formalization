import OrdinalMST.Network.NetRegions

/-! # Every retained edge has an adjacency of nearest-site regions -/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical
variable {N V : Type*} [MetricSpace N] [MetricSpace V]
  {P : V → N} {B : Finset (N × N)} {length : N × N → ℝ}

theorem Regions.on_path (reg : Regions P) (iso : ∀ i j, dist (P i) (P j) = dist i j)
    (mode : Function.Surjective P ∨ StrictRows V)
    {x y : V} (hl : EmptyLens x y) {u : N}
    (line : dist (P x) u + dist u (P y) = dist (P x) (P y)) :
    reg.pick u = x ∨ reg.pick u = y := by
  by_contra! ne
  let z := reg.pick u
  have nx : x ≠ z := Ne.symm ne.1
  have ny : y ≠ z := Ne.symm ne.2
  have tx := dist_triangle (P x) u (P z)
  have ty := dist_triangle (P y) u (P z)
  rw [iso] at tx ty line
  rw [dist_comm (P y) u] at ty
  rcases mode with full|strict
  · obtain ⟨i,rfl⟩ := full u
    have hz : dist (P i) (P z) = 0 :=
      le_antisymm ((reg.near (P i) i).trans_eq (dist_self _)) dist_nonneg
    have a := dist_pos.mpr nx
    have b := dist_pos.mpr ny
    rcases hl z with h|h <;> linarith
  · have left : dist u (P z) ≤ dist (P x) u := by rw [dist_comm (P x) u]; exact reg.near u x
    have right : dist u (P z) ≤ dist u (P y) := reg.near _ _
    have hxy : x ≠ y := by
      intro eq
      subst y
      rw [dist_self] at line
      linarith [dist_pos.mpr nx]
    rcases hl z with h|h
    · exact strict x y z hxy nx ny (by linarith)
    · exact strict y x z hxy.symm ny nx (by rw [dist_comm y x]; linarith)

theorem Regions.portal [Fintype N] (reg : Regions P) (iso : ∀ i j, dist (P i) (P j) = dist i j)
    (net : Shortest B length) (mode : Function.Surjective P ∨ StrictRows V)
    {x y : V} (ne : x ≠ y) (lens : EmptyLens x y) :
    ∃ f ∈ B, (reg.pick f.1 = x ∧ reg.pick f.2 = y) ∨
      (reg.pick f.1 = y ∧ reg.pick f.2 = x) := by
  have inj : Function.Injective P := fun i j h => dist_eq_zero.mp (by rw [← iso, h, dist_self])
  let A := Finset.univ.filter fun u => reg.pick u = x ∧
    dist (P x) u + dist u (P y) = dist (P x) (P y)
  have mem : P x ∈ A := by simp [A,reg.fixed inj]
  obtain ⟨u,hu,hm⟩ := Finset.exists_min_image A (fun u => dist u (P y)) ⟨_,mem⟩
  obtain ⟨pick,line⟩ := (Finset.mem_filter.mp hu).2
  have hn : u ≠ P y := fun eq => ne (pick.symm.trans ((congrArg reg.pick eq).trans (reg.fixed inj y)))
  obtain ⟨v,edge,step',closer⟩ := net.advance _ _ hn
  have seg : dist (P x) v + dist v (P y) = dist (P x) (P y) :=
    le_antisymm (by linarith [dist_triangle (P x) u v]) (dist_triangle _ _ _)
  have other := (reg.on_path iso mode lens seg).resolve_left fun h =>
    closer.not_ge (hm v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,seg⟩))
  rcases edge with h|h
  · exact ⟨_,h,Or.inl ⟨pick,other⟩⟩
  · exact ⟨_,h,Or.inr ⟨other,pick⟩⟩

end OrdinalMST.Plane
end
