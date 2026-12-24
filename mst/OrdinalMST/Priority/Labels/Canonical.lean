import OrdinalMST.Priority.Labels.Ramsey
import OrdinalMST.Priority.Rule

/-! # Reducing arbitrary priorities to two rules on a subset

On a < b < c < d, both rules prefer ab to cd and ac to bd. The minimum
rule prefers ad to bc, while the maximum rule prefers bc to ad.
-/
namespace OrdinalMST.Priority
variable {n m : ℕ} {p : Fin n → Fin n → ℕ} {e : Fin m → Fin n}

def Pattern (p : Fin n → Fin n → ℕ) (e : Fin m → Fin n) (X Y Z : Prop) : Prop :=
  ∀ a b c d, a < b → b < c → c < d →
    (p (e a) (e b) < p (e c) (e d) ↔ X) ∧
    (p (e a) (e c) < p (e b) (e d) ↔ Y) ∧
    (p (e a) (e d) < p (e b) (e c) ↔ Z)

def Canonical (p : Fin n → Fin n → ℕ) (e : Fin m → Fin n) : Prop :=
  Pattern p e True True True ∨ Pattern p e True True False

private theorem flip {a b c d : Fin m} (hp : Fixed p) (he : Function.Injective e)
    (ab : a ≠ b) (cd : c ≠ d) (ac : a ≠ c) (ad : a ≠ d) :
    p (e d) (e c) < p (e b) (e a) ↔ ¬p (e a) (e b) < p (e c) (e d) := by
  rw [hp.symm (e d),hp.symm (e b),not_lt]
  have ne : p (e a) (e b) ≠ p (e c) (e d) := by
    intro eq
    rcases hp.distinct (he.ne ab) (he.ne cd) eq with h|h
    · exact he.ne ac h.1
    · exact he.ne ad h.1
  exact ⟨le_of_lt, fun h => lt_of_le_of_ne h ne.symm⟩

private theorem reverse {Y Z : Prop} (hp : Fixed p) (he : Function.Injective e)
    (pat : Pattern p e False Y Z) : Pattern p (e ∘ Fin.rev) True (¬ Y) Z := by
  intro a b c d h k l
  have i := Fin.rev_lt_rev.mpr l
  have j := Fin.rev_lt_rev.mpr k
  have t := Fin.rev_lt_rev.mpr h
  obtain ⟨x,y,z⟩ := pat _ _ _ _ i j t
  simp only [Function.comp_apply]
  refine ⟨?_,?_,?_⟩
  · rw [flip hp he i.ne t.ne (i.trans j).ne ((i.trans j).trans t).ne,x]
    simp
  · rw [flip hp he (i.trans j).ne (j.trans t).ne i.ne ((i.trans j).trans t).ne,y]
  · rw [hp.symm (e a.rev),hp.symm (e b.rev)]
    exact z

private theorem forward {Y Z : Prop} (hm : 6 ≤ m)
    (pat : Pattern p e True Y Z) : Canonical p e := by
  have hy : Y := by
    by_contra bad
    let i : Fin 6 → Fin m := fun x => ⟨x.val, lt_of_lt_of_le x.isLt hm⟩
    have lt {a b : Fin 6} (h : a < b) : i a < i b := h
    have opp {a b c d} (h : a < b) (k : b < c) (l : c < d) :
        p (e b) (e d) ≤ p (e a) (e c) :=
      le_of_not_gt fun q => bad ((pat a b c d h k l).2.1.mp q)
    have x := (pat (i 0) (i 2) (i 3) (i 5)
      (lt (by decide)) (lt (by decide)) (lt (by decide))).1.mpr trivial
    exact x.not_ge (le_trans (opp (a := i 2) (b := i 3) (c := i 4) (d := i 5)
      (lt (by decide)) (lt (by decide)) (lt (by decide))) (le_trans
        (opp (a := i 1) (b := i 2) (c := i 3) (d := i 4)
          (lt (by decide)) (lt (by decide)) (lt (by decide)))
        (opp (a := i 0) (b := i 1) (c := i 2) (d := i 3)
          (lt (by decide)) (lt (by decide)) (lt (by decide)))))
  by_cases hz : Z
  · left; simpa only [hy,hz] using pat
  · right; simpa only [hy,hz] using pat

private def color (p : Fin n → Fin n → ℕ) : List (Fin n) → Bool × Bool × Bool
  | [a,b,c,d] => (decide (p a b < p c d),decide (p a c < p b d),decide (p a d < p b c))
  | _ => (false,false,false)

theorem canonical_labels (m : ℕ) (hm : 6 ≤ m) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin n → Fin n → ℕ, Fixed p →
      ∃ e : Fin m → Fin n, Function.Injective e ∧ Canonical p e := by
  obtain ⟨N,hN⟩ := Ramsey.homogeneous (Bool × Bool × Bool) 4 m
  refine ⟨N,?_⟩
  intro n size p hp
  obtain ⟨s,_,card,⟨x,y,z⟩,mono⟩ := hN (Fin n) Finset.univ (by simpa using size) (color p)
  let f := s.orderEmbOfFin card
  have mem (a : Fin m) : f a ∈ s := s.orderEmbOfFin_mem card a
  have pat : Pattern p f (x = true) (y = true) (z = true) := by
    intro a b c d h k l
    have eq := mono [f a,f b,f c,f d] rfl (by
      simp [h,k,l,h.trans k,k.trans l,(h.trans k).trans l]) (by simp [mem])
    simp only [color, Prod.mk.injEq] at eq
    rw [← eq.1,← eq.2.1,← eq.2.2]
    simp
  by_cases hx : x = true
  · exact ⟨f,f.injective,forward hm (by simpa only [hx,eq_self] using pat :
      Pattern p f True (y = true) (z = true))⟩
  · have r := reverse hp f.injective (show Pattern p f False (y = true) (z = true)
      by simpa [hx] using pat)
    exact ⟨_,f.injective.comp Fin.rev_injective,forward hm r⟩

end OrdinalMST.Priority
