import OrdinalMST.Priority.Arms.Links
import OrdinalMST.Priority.Arms.Five

/-! # Accounting for the five arms and their four bridges -/
noncomputable section
namespace OrdinalMST.Priority.Arms
variable {A : Type} {L : ℕ} {R : A → A → Prop} {M G : ℝ}
  (P : Piece A (4*L))

def fiveReq (R : A → A → Prop) (x y : Fin 5 × A) : Prop :=
  (x.1 = y.1 ∧ R x.2 y.2) ∨
  (x.1.val + 1 = y.1.val ∧ x.2 = P.origin ∧ y.2 = P.origin)

theorem five_layout (a : Layout P.d R Set.univ M G) :
    Layout (five P).d (fiveReq P R) Set.univ (5*M + 4*L) (5*G + 12*L) := by
  let D := (five P).d
  let Q := fiveReq P R
  let upto (i : Fin 5) : Set (Fin 5 × A) := {x | x.1.val ≤ i.val}
  let row (i : Fin 5) : Set (Fin 5 × A) := {x | x.1 = i}
  have one (i : Fin 5) : Layout D Q (row i) M G := by
    let f := fun x : A => (i,x)
    have eq : f '' Set.univ = row i := by
      ext ⟨j,x⟩
      simp [row, f,eq_comm]
    rw [← eq]
    exact a.embed f (fun _ _ e => congrArg Prod.snd e) (by intros; simp [D,f,five,fiveDist])
      fun _ _ h => Or.inl ⟨rfl,h⟩
  have all (i : Fin 5) : Layout D Q (upto i)
      ((i.val + 1 : ℝ)*M + (i.val : ℝ)*L) ((i.val + 1 : ℝ)*G + (i.val : ℝ)*(3*L)) := by
    induction i using Fin.induction with
    | zero =>
      have eq : upto 0 = row 0 := by
        ext ⟨j,x⟩
        change j.val ≤ 0 ↔ j = 0
        omega
      simpa [eq] using one 0
    | succ i ih =>
      let j := i.castSucc
      let k := i.succ
      have adj : j.val + 1 = k.val := rfl
      have dis : Disjoint (upto j) (row k) := by
        apply Set.disjoint_left.mpr
        rintro ⟨w,x⟩ (h : w.val ≤ j.val) (e : w = k)
        omega
      have eq : upto j ∪ row k = upto k := by
        ext ⟨w,x⟩
        change w.val ≤ j.val ∨ w = k ↔ w.val ≤ k.val
        omega
      have joined := ih.link (one k) dis (a := (j,P.tip)) (b := (k,P.tip))
        (u := (j,P.origin)) (v := (k,P.origin)) (Nat.le_refl _) rfl (Nat.le_refl _) rfl
        (Or.inr ⟨adj,rfl,rfl⟩)
      obtain ⟨high,low⟩ := bridge_costs P adj
      change D (j,P.origin) (k,P.origin) = _ at high
      change D (j,P.tip) (k,P.tip) = _ at low
      change Layout D Q (upto j ∪ row k) _ _ at joined
      rw [eq,low,high] at joined
      apply joined.change <;> simp only [Fin.val_succ,Fin.coe_castSucc] <;> push_cast <;> ring
  have eq : upto 4 = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    change x.1.val ≤ 4
    omega
  have t := all 4
  rw [eq,show (4:Fin 5).val = 4 from rfl] at t
  apply t.change <;> push_cast <;> ring

end OrdinalMST.Priority.Arms
end
