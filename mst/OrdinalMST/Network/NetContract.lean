import OrdinalMST.Network.NetLift
import OrdinalMST.Network.NetDrawing

/-! # Contracting site regions

Push the currents into the network. After summing the side differences
there, edges inside a single region contribute zero. Each remaining term
comes from the unique crossing selected for a pair of sites.
-/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical
variable {V N : Type*} [MetricSpace V] [Fintype N]
    {E : Finset (V × V)} {B : Finset (N × N)} {P : V → N} {π : N → V}

theorem contract (planar : Planar B) (clean : Clean E)
    (pass : ∀ e ∈ E, ∃ f z, Passage B P π e f z) (a : V) : Faces E a a := by
  intro J D flow
  have choose_all (e : V × V) : ∃ f z, e ∈ E → Passage B P π e f z := by
    by_cases h : e ∈ E
    · obtain ⟨f,z,hf⟩ := pass e h
      exact ⟨f,z,fun _ => hf⟩
    · exact ⟨(P a,P a),0,fun he => (h he).elim⟩
  choose gate z H using choose_all
  have inj : Set.InjOn gate ↑E := by
    intro e he d hd eq
    have hp := H d hd
    rw [←eq] at hp
    exact (H e he).unique hp (fun h => clean.unique e he (h.symm ▸ hd))
  let K := fun (f : N × N) (i : Option (V × V)) => ∑ e ∈ E, J e i * z e f
  have hK (i : Option (V × V)) : Flux B Prod.fst Prod.snd (fun f => K f i) (P a) (P a) 0 := by
    intro q
    simp only [K, Finset.sum_mul]
    rw [Finset.sum_comm]
    have reduced : (∑ e ∈ E, ∑ f ∈ B, J e i * z e f * (q f.2 - q f.1)) =
        ∑ e ∈ E, J e i * (q (P e.2) - q (P e.1)) := by
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [mul_assoc, ← Finset.mul_sum, (H e he).unitFlow q,one_mul]
    rw [reduced, flow i (fun u => q (P u))]
    simp
  obtain ⟨L,hl⟩ := planar.integrate (P a) K hK
  have sub : E.image gate ⊆ B := by
    intro f hf
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
    exact (H e he).mem
  have single (e : V × V) (he : e ∈ E) (i : Option (V × V)) :
      K (gate e) i = J e i * z e (gate e) := by
    refine Finset.sum_eq_single_of_mem e he ?_
    intro d hd hne
    rw [(H d hd).zero _ (H e he).mem ((H e he).cross (clean.ne e he))
      (fun eq => hne (inj hd he eq.symm)), mul_zero]
  let base := fun e => if z e (gate e) = 1 then L (gate e) else L (gate e) - J e
  refine ⟨base,fun p => ?_⟩
  let q := fun i u => p i (π u)
  let term := change L (fun f => L f + K f) q
  have vanish (f : N × N) (hf : f ∈ B) (hn : f ∉ E.image gate) : term f = 0 := by
    by_cases eq : π f.1 = π f.2
    · simp [term,change,q,eq]
    · have empty : K f = 0 := by
        funext i
        exact Finset.sum_eq_zero fun e he => by
          have ne : f ≠ gate e := fun h => hn (h.symm ▸ Finset.mem_image_of_mem gate he)
          rw [(H e he).zero f hf eq ne,mul_zero]
      simp [term,change,empty]
  have total : ∑ e ∈ E, term (gate e) = 0 := by
    rw [← Finset.sum_image inj, Finset.sum_subset sub vanish]
    exact hl q
  rw [sub_self, ← total]
  refine Finset.sum_congr rfl fun e he => ?_
  rcases (H e he).dir with ⟨a,b,c⟩|⟨a,b,c⟩
  · have jk : K (gate e) = J e := by funext i; rw [single e he i,c,mul_one]
    simp only [term,change,q,base,if_pos c,a,b,jk]
  · have jk : K (gate e) = -J e := by
      funext i
      rw [single e he i,c,mul_neg_one,Pi.neg_apply]
    have hn : z e (gate e) ≠ 1 := by rw [c]; norm_num
    simp only [term,change,q,base,if_neg hn,a,b,jk,sub_add_cancel, ← sub_eq_add_neg]
    ring

end OrdinalMST.Plane
end
