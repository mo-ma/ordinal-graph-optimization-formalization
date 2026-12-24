import OrdinalMST.Network.NetRegions

/-! # Routing a unit current through two connected regions -/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical
variable {N V : Type*} {B : Finset (N × N)} {P : V → N} {π : N → V}

structure Passage (B : Finset (N × N)) (P : V → N) (π : N → V)
    (e : V × V) (f : N × N) (z : N × N → ℝ) : Prop where
  mem : f ∈ B
  unitFlow : Flux B Prod.fst Prod.snd z (P e.1) (P e.2) 1
  zero : ∀ g ∈ B, π g.1 ≠ π g.2 → g ≠ f → z g = 0
  dir : (π f.1 = e.1 ∧ π f.2 = e.2 ∧ z f = 1) ∨
        (π f.1 = e.2 ∧ π f.2 = e.1 ∧ z f = -1)

theorem region_flow {u v : N} (p : EdgesReach (inner B π).toList u v) :
    ∃ z : N × N → ℝ, Flux B Prod.fst Prod.snd z u v 1 ∧ ∀ g, π g.1 ≠ π g.2 → z g = 0 := by
  obtain ⟨j,hj⟩ := flow_path _ p
  refine ⟨fun f => if π f.1 = π f.2 then j f else 0, ?_, fun f h => if_neg h⟩
  intro q
  have h := hj q
  rw [Finset.toList_toFinset, inner, Finset.sum_filter] at h
  simpa only [ite_mul,zero_mul] using h

theorem passage (conn : ∀ u, EdgesReach (inner B π).toList u (P (π u)))
    {e : V × V} (ne : e.1 ≠ e.2) {f : N × N} (hf : f ∈ B)
    (dir : (π f.1 = e.1 ∧ π f.2 = e.2) ∨ (π f.1 = e.2 ∧ π f.2 = e.1)) :
    ∃ z, Passage B P π e f z := by
  obtain ⟨l,fl,zl⟩ := region_flow (conn f.1)
  obtain ⟨r,fr,zr⟩ := region_flow (conn f.2)
  let j (g : N × N) := r g - l g + (if g = f then 1 else 0)
  have jj : Flux B Prod.fst Prod.snd j (P (π f.1)) (P (π f.2)) 1 := by
    intro q
    simp only [j,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,fr q,fl q,
      ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',if_pos hf]
    ring
  have zero (g : N × N) (h : π g.1 ≠ π g.2) (ng : g ≠ f) : j g = 0 := by
    simp [j,zl g h,zr g h,ng]
  have val : j f = 1 := by
    have hn : π f.1 ≠ π f.2 := by rcases dir with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,ne,Ne.symm ne]
    simp [j,zl f hn,zr f hn]
  rcases dir with ⟨a,b⟩|⟨a,b⟩
  · rw [a,b] at jj
    exact ⟨j,hf,jj,fun g _ => zero g, Or.inl ⟨a,b,val⟩⟩
  · rw [a,b] at jj
    refine ⟨fun g => -j g,hf,?_,fun g _ h ng => by simp [zero g h ng],Or.inr ⟨a,b,by rw [val]⟩⟩
    intro q
    simp only [neg_mul,Finset.sum_neg_distrib,jj q]
    ring

theorem Passage.cross {e : V × V} {f : N × N} {z : N × N → ℝ} (h : Passage B P π e f z)
    (ne : e.1 ≠ e.2) : π f.1 ≠ π f.2 := by
  rcases h.dir with ⟨a,b,_⟩|⟨a,b,_⟩ <;> simp [a,b,ne,Ne.symm ne]

theorem Passage.unique {e d : V × V} {f : N × N} {z y : N × N → ℝ}
    (h : Passage B P π e f z) (k : Passage B P π d f y) (nr : e.swap ≠ d) : e = d := by
  rcases h.dir with ⟨a,b,_⟩|⟨a,b,_⟩ <;> rcases k.dir with ⟨c,g,_⟩|⟨c,g,_⟩
  · exact Prod.ext (a.symm.trans c) (b.symm.trans g)
  · exact (nr (Prod.ext (b.symm.trans g) (a.symm.trans c))).elim
  · exact (nr (Prod.ext (a.symm.trans c) (b.symm.trans g))).elim
  · exact Prod.ext (b.symm.trans g) (a.symm.trans c)

end OrdinalMST.Plane
end
