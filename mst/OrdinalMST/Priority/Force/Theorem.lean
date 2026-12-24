import OrdinalMST.Priority.Force.Recursion
import OrdinalMST.Priority.Force.Sort

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

variable {b : Cost} {D : Design b}

theorem toArrangement (U : Device D) (low : Bool) :
    Arrangement D (@Fintype.card U.Lab U.finite) low := by
  letI := U.finite
  obtain ⟨w,hw⟩ := U.flex low 0 1 (by decide)
  have play := hw w (fun _ _ => rfl)
  obtain ⟨f,hf⟩ := sorted w
  let π := U.cov.f ∘ f.symm
  let tag := pull U.s f.symm
  refine ⟨π,tag,U.cov.onto.comp f.symm.surjective,fun i j => U.tags.sym _ _,?_⟩
  intro r h x y req
  have inj := f.injective
  have openAt {i j : U.Lab} {k} (o : ReadyR (pull r f) k i j) :
      OpenAt r k (f i) (f j) := by
    intro z nz lt
    obtain ⟨l,rfl⟩ := f.surjective z
    exact o l (fun e => nz (congrArg f e)) lt
  have run : Run U.X.d U.s w low (pull r f) := by
    refine ⟨⟨fun _ _ => h.order.symm _ _,?_⟩,?_,?_⟩
    · intro i j a c ne nd eq
      rcases h.order.distinct (inj.ne ne) (inj.ne nd) eq with p|p
      · exact .inl ⟨inj p.1,inj p.2⟩
      · exact .inr ⟨inj p.1,inj p.2⟩
    · intro i j a ne na lt
      apply h.row (inj.ne ne) (inj.ne na)
      simpa only [copied,π,tag,pull,Function.comp_apply,f.symm_apply_apply,U.cov.dist] using lt
    · intro i j a c _ ne nd lt ai aj ci cj ha hc
      exact compareScore hf (h.choose (inj.ne ne) (inj.ne nd) lt
        (inj.ne ai) (inj.ne aj) (inj.ne ci) (inj.ne cj) (openAt ha) (openAt hc))
  obtain ⟨i,j,rfl,rfl,hij⟩ := U.cov.need x y req
  exact ⟨f i,f j,by simp [π],by simp [π],liftHit (play.works _ run i j hij)⟩

end OrdinalMST.Priority.Arms.Force

namespace OrdinalMST.Priority.Arms

/-- Both canonical orders admit an arrangement on the same number of labels. -/
theorem forcing : Forcing := by
  intro h j
  obtain ⟨U⟩ := Force.devices h j
  letI := U.finite
  letI := (design h j).finite
  exact ⟨Fintype.card U.Lab,(Force.sixSites h j).trans
    (Fintype.card_le_of_surjective U.cov.f U.cov.onto),Force.toArrangement U⟩

/-- Every fixed priority on sufficiently many labels has a strict metric
on which every compatible scan exceeds 118/55 minus epsilon times optimum. -/
theorem lower_bound (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin n → Fin n → ℕ, Fixed p → Hard p (118/55 - ε) :=
  lower_of_forcing forcing ε pos

end OrdinalMST.Priority.Arms
end
