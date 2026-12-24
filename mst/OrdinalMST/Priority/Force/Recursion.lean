import OrdinalMST.Priority.Force.Assign

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

/-- After the first seed round, only the spare at the tip has to be
retained when the construction is nested. -/
structure Device {b : Cost} (D : Design b) where
  Lab : Type
  finite : Fintype Lab
  X : Piece Lab D.L
  R : Rel Lab
  cov : Cover X R D.space D.need
  spare : Lab
  tipCopy : cov.f spare = D.space.tip
  s : Matrix Lab
  k : ℕ
  tags : Tags s k
  flex : Flexible X R s (fun l x => l = true ∧ x = spare)

variable {e b : Cost} {E : Design e} {D : Design b}

theorem start (U : SeedData E) : Nonempty (Device E) := by
  obtain ⟨x,hx,free⟩ := U.spare E.space.tip
  exact ⟨⟨U.Lab,U.finite,U.X,U.R,U.cov,x,hx,U.s,U.k,U.tags,
    U.flex.restrict (by rintro _ _ ⟨_,rfl⟩; exact free)⟩⟩

/-- The same common units as in Arms.combine. The forgetful map
carries the selected representatives onto the original design. -/
theorem step (U : SeedData E) (V : Device D) {m : E.Site}
    (center : ∀ x, 2 * E.space.d x m ≤ E.L) : Nonempty (Device (combine E m D)) := by
  letI := U.finite
  letI := V.finite
  obtain ⟨z,hz,fz⟩ := U.spare m
  obtain ⟨q,hq,fq⟩ := U.spare E.space.origin
  let l := E.L * D.L
  have len : (2 * D.L) * E.L = 2 * l := by unfold l; ring
  let base := resize U.X (2*D.L) (2*l) len
  let small := V.X.scale E.L
  let k := max U.k V.k
  have frame : ∃ F : Frame base small U.R V.R U.s V.s k,
      F.z = z ∧ F.u = V.spare := by
    refine ⟨⟨z,q,V.spare,Nat.mul_pos E.pos D.pos,?_,?_,?_,?_,
      U.tags.up (le_max_left _ _),V.tags.up (le_max_right _ _),?_,V.flex.scale E.pos⟩,rfl,rfl⟩
    · intro x
      change 2*D.L * U.X.d x z ≤ E.L*D.L
      rw [U.cov.dist,hz]
      have h := Nat.mul_le_mul_right D.L (center (U.cov.f x))
      convert h using 1
      ring
    · intro x
      change 2*D.L * U.X.d q x = 2*D.L * U.X.d U.X.origin x
      rw [U.cov.dist,U.cov.dist,hq,U.cov.origin]
    · rintro eq
      exact U.flex.notOrigin (low := true) (eq ▸ fq)
    · change E.L * V.X.d V.spare V.X.tip = 0
      rw [V.cov.dist,V.tipCopy,V.cov.tip,D.space.zero,Nat.mul_zero]
    · apply (U.flex.resize (Nat.mul_pos (by decide) D.pos) len).restrict
      rintro _ _ (rfl|rfl)
      · exact fz
      · exact fq
  obtain ⟨F,ez,eu⟩ := frame
  let bc := U.cov.resize (2*D.L) (2*l) len
  let sc := V.cov.scale E.L
  let wc := thirdCover bc sc (z := F.z) (z' := m) (ez ▸ hz)
  let fc := sc.scale 2
  let ac := lineCover fc fc wc (v := .inl base.tip)
    (v' := .inl E.space.tip) (congrArg Sum.inl U.cov.tip)
  refine ⟨⟨Fin 5 × Arm U.Lab V.Lab,inferInstance,five F.P,F.req,fiveCover ac,
    (4,F.extra),?_,F.tag,_,F.tags,F.flex⟩⟩
  change ((4,first (V.cov.f F.u)) : Fin 5 × Arm E.Site D.Site) = (4,first D.space.tip)
  rw [eu,V.tipCopy]

theorem devices (h j : ℕ) : Nonempty (Device (design h j)) := by
  induction j with
  | zero => exact start (tripleData (seeds h))
  | succ j ih =>
    obtain ⟨V⟩ := ih
    exact step (tripleData (seeds h)) V (centered h)

theorem twoSites (T : Design b) : 2 ≤ @Fintype.card T.Site T.finite := by
  letI := T.finite
  apply Fintype.one_lt_card_iff.mpr
  refine ⟨T.space.origin,T.space.tip,?_⟩
  intro eq
  have h := T.space.span
  rw [eq,T.space.zero] at h
  exact T.pos.ne h

theorem sixSites (h j : ℕ) : 6 ≤ @Fintype.card (design h j).Site (design h j).finite := by
  cases j with
  | zero =>
    let U := seedDesign h
    letI := U.finite
    change 6 ≤ Fintype.card (U.Site ⊕ U.Site ⊕ U.Site)
    rw [Fintype.card_sum,Fintype.card_sum]
    have := twoSites U
    omega
  | succ j =>
    let U := triple (seedDesign h)
    let V := design h j
    letI := U.finite
    letI := V.finite
    change 6 ≤ Fintype.card (Fin 5 × (V.Site ⊕ V.Site ⊕ (U.Site ⊕ V.Site)))
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
    have := twoSites V
    omega

end OrdinalMST.Priority.Arms.Force
end
