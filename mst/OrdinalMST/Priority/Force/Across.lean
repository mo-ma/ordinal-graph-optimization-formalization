import OrdinalMST.Priority.Force.Prefix

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}
variable {P : Piece A (4*L)} {s : Matrix A} {q c : A} {k : ℕ}
  {w : Fin 5 → A → ℕ} {r : Matrix (Fin 5 × A)} {i j : Fin 5}

/-- Descend on rank when a cheaper crossing blocks a proposed shortcut. -/
theorem descending {r : Matrix A} {u v : A}
    (side : A → Prop) (x : side u) (y : ¬side v)
    (step : ∀ a b, side a → ¬side b → r u v ≤ r a b ∨
      (∃ i, side i ∧ r i b < r a b) ∨ ∃ j, ¬side j ∧ r a j < r a b) :
    Accepted r u v := by
  apply cut side x y
  suffices aux : ∀ n a b, r a b = n → side a → ¬side b → r u v ≤ r a b from
    fun a b => aux _ a b rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b e ha hb
    rcases step a b ha hb with le|⟨i,hi,lt⟩|⟨j,hj,lt⟩
    · exact le
    · exact (ih _ (lt.trans_eq e) i _ rfl hi hb).trans lt.le
    · exact (ih _ (lt.trans_eq e) _ j rfl ha hj).trans lt.le

theorem gap_eq {a b : Fin 5} (L : ℕ) (ha : a.val ≤ b.val) :
    gapCost L a b = b.val * L - a.val * L := by
  have := Nat.mul_le_mul_right L ha
  unfold gapCost; omega

theorem gap_sum {a b : Fin 5} (L : ℕ) (ai : a.val ≤ i.val) (ij : i.val ≤ j.val)
    (jb : j.val ≤ b.val) :
    gapCost L a b = gapCost L a i + gapCost L i j + gapCost L j b := by
  rw [gap_eq L (ai.trans (ij.trans jb)),gap_eq L ai,gap_eq L ij,gap_eq L jb]
  have := Nat.mul_le_mul_right L ai
  have := Nat.mul_le_mul_right L ij
  have := Nat.mul_le_mul_right L jb
  omega

def Spot (P : Piece A (4*L)) (q x : A) := x = P.origin ∨ x = q

variable (G : Rail P s k q c w low)
  (h : Run (fiveDist P) (railTag P s k q) (railW w) low r)
include G h

omit h in
theorem Rail.zeroSpot {x y : Fin 5 × A} (eq : fiveDist P x y = 0) : x.1 = y.1 := by
  by_contra n
  have := gap_pos L n
  have := G.pos
  simp only [fiveDist,n,if_false] at eq
  omega

omit h in
theorem Rail.zeroOther {a x : A} (ha : Spot P q a) (eq : P.d x a = 0) (ne : x ≠ a) :
    ¬Spot P q x := by
  have far : P.d P.origin q = 4 * L := (G.copy _).trans P.span
  have := G.pos
  rintro (e|e) <;> rcases ha with f|f <;> subst x a <;> first
    | exact ne rfl
    | omega
    | rw [P.comm] at eq; omega

theorem Rail.duplicates {v x y : A} (adj : i.val + 1 = j.val) (hv : Spot P q v)
    (hx : P.d x v = 0) (hy : P.d y v = 0) :
    r (i,v) (j,v) ≤ r (i,x) (j,y) := by
  have ij : i ≠ j := by omega
  have ji := Ne.symm ij
  have x0 : (five P).d (i,x) (i,v) = 0 := by simp [five,fiveDist,hx]
  have y0 : (five P).d (j,y) (j,v) = 0 := by simp [five,fiveDist,hy]
  have small : railKey P.origin q i j v v < 6 := by
    rcases hv with e|e <;> subst v
    · have n : ¬(min i.val j.val = 0 ∧ max i.val j.val = 4) := by omega
      simp only [railKey,and_self,if_true,n,if_false]; omega
    · simp [railKey,G.ne.symm]
  by_cases ex : x = v
  · subst x
    by_cases ey : y = v
    · rw [ey]
    obtain ⟨ny,ny'⟩ := not_or.mp (G.zeroOther hv hy ey)
    apply le_of_lt
    apply h.tie (by simp [ij]) (by simp [ij])
    · exact ((five P).tri (i,v) (j,y) (j,v)).trans (by rw [y0,add_zero]; exact le_rfl)
    · simp only [railTag,ij,if_false]
      have key : railKey P.origin q i j v y = 6 := by
        rcases hv with e|e <;> subst v <;> simp [railKey,ny,ny']
      rw [key]; omega
  obtain ⟨nx,nx'⟩ := not_or.mp (G.zeroOther hv hx ex)
  rw [h.sym (i,x)]
  by_cases ey : y = v
  · subst y; rw [h.sym (i,v)]
    apply le_of_lt
    apply h.tie (by simp [ji]) (by simp [ji])
    · exact ((five P).tri (j,v) (i,x) (i,v)).trans (by rw [x0,add_zero]; exact le_rfl)
    · rw [G.tagsAll.sym (j,v) (i,v)]
      simp only [railTag,ij,ji,if_false]
      have key : railKey P.origin q j i v x = 6 := by
        rcases hv with e|e <;> subst v <;> simp [railKey,nx,nx']
      rw [key]; omega
  obtain ⟨ny,ny'⟩ := not_or.mp (G.zeroOther hv hy ey)
  have prev : r (i,v) (j,v) ≤ r (i,v) (j,y) := by
    apply le_of_lt
    apply h.tie (by simp [ij]) (by simp [ij])
    · exact ((five P).tri (i,v) (j,y) (j,v)).trans (by rw [y0,add_zero]; exact le_rfl)
    · simp only [railTag,ij,if_false]
      have key : railKey P.origin q i j v y = 6 := by
        rcases hv with e|e <;> subst v <;> simp [railKey,ny,ny']
      rw [key]; omega
  rw [h.sym (i,v) (j,y)] at prev
  apply prev.trans
  apply le_of_lt
  apply h.tie (by simp [ji]) (by simp [ji])
  · exact ((five P).tri (j,y) (i,x) (i,v)).trans (by rw [x0,add_zero]; exact le_rfl)
  · rcases hv with e|e <;> subst v <;> simp [railTag,railKey,ji,nx,nx',ny,ny']

omit h in
theorem Rail.route {a b : Fin 5} (x y : A) (ai : a.val ≤ i.val)
    (adj : i.val + 1 = j.val) (jb : j.val ≤ b.val) :
    ∃ v, Spot P q v ∧
      fiveDist P (a,x) (i,v) + fiveDist P (i,v) (j,v) + fiveDist P (j,v) (b,y)
        ≤ fiveDist P (a,x) (b,y) := by
  have total := gap_sum L ai (show i.val ≤ j.val by omega) jb
  have ab : a ≠ b := by omega
  have ij : i ≠ j := by omega
  have eq : P.d q P.tip = 0 := (G.copy q).symm.trans (P.zero _)
  simp only [fiveDist,ab,ij,if_false]
  by_cases mode : P.d x P.origin + 3 * gapCost L a b + P.d y P.origin ≤
      P.d x P.tip + gapCost L a b + P.d y P.tip
  · refine ⟨P.origin,.inl rfl,?_⟩
    rw [P.zero, P.comm P.origin y]
    split_ifs <;> omega
  · refine ⟨q,.inr rfl,?_⟩
    rw [eq, P.comm q y, G.copy x,G.copy y]
    split_ifs <;> omega

theorem Rail.accept (adj : i.val + 1 = j.val) (nc : c ≠ P.origin) :
    Accepted r (i,P.origin) (j,P.origin) := by
  apply descending (fun x => x.1.val ≤ i.val) le_rfl (by simp;omega)
  rintro ⟨a,x⟩ ⟨b,y⟩ (ai : a.val ≤ i.val) (bi : ¬ b.val ≤ i.val)
  have jb : j.val ≤ b.val := by omega
  obtain ⟨v,hv,le⟩ := G.route x y ai adj jb
  by_cases dx : fiveDist P (a,x) (i,v) = 0
  · by_cases dy : fiveDist P (j,v) (b,y) = 0
    · have ea : a = i := G.zeroSpot dx
      have eb : j = b := G.zeroSpot dy
      subst a b
      simp only [fiveDist,if_true] at dx dy
      have ee := G.duplicates h adj hv dx ((P.comm _ _).trans dy)
      left
      rcases hv with e|e <;> subst v
      · exact ee
      · exact (G.forced h adj nc).le.trans ee
    right; right
    refine ⟨(j,v),show ¬ j.val ≤ i.val by omega,?_⟩
    apply h.lt (by simp; omega) (by simp; omega)
    have tri := five_triangle P (a,x) (i,v) (j,v)
    omega
  right; left
  refine ⟨(i,v),le_rfl,?_⟩
  rw [h.sym (i,v),h.sym (a,x)]
  apply h.lt (by simp; omega) (by simp; omega)
  rw [five_comm P (b,y) (i,v),five_comm P (b,y) (a,x)]
  have tri := five_triangle P (i,v) (j,v) (b,y)
  omega

end OrdinalMST.Priority.Arms.Force
end
