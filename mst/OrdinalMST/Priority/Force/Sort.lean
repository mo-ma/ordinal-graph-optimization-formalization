import OrdinalMST.Priority.Force.Run

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

/-- Replace integer levels by distinct labels in nondecreasing order.
The second coordinate is an arbitrary enumeration within a level. -/
theorem sorted [Fintype A] (w : A → ℕ) :
    ∃ f : A ≃ Fin (Fintype.card A), Monotone (w ∘ f.symm) := by
  let n := Fintype.card A
  let e := Fintype.equivFin A
  let key (x : A) := w x * n + (e x).val
  have le {x y : A} (h : key x ≤ key y) : w x ≤ w y := by
    by_contra! lt
    have l := Nat.mul_le_mul_right n lt
    rw [Nat.succ_mul] at l
    have t : (e y).val < n := (e y).isLt
    unfold key at h
    omega
  have inj : Function.Injective key := by
    intro x y h
    have eq := le_antisymm (le h.le) (le h.ge)
    apply e.injective
    apply Fin.ext
    unfold key at h
    rw [eq] at h
    exact Nat.add_left_cancel h
  letI := LinearOrder.lift' key inj
  let g := Fintype.orderIsoFinOfCardEq A rfl
  exact ⟨g.symm.toEquiv,fun _ _ h => le (g.monotone h)⟩

variable {m : ℕ} {f : A ≃ Fin m} {w : A → ℕ}

theorem compareScore (h : Monotone (w ∘ f.symm)) {a b x y}
    (c : score low (f a) (f b) ≤ score low (f x) (f y)) :
    price low (w a) (w b) ≤ price low (w x) (w y) := by
  have t := h c
  cases low
  · simp only [score,Bool.false_eq_true,if_false] at t
    rw [h.map_max,h.map_max] at t
    simpa [price] using t
  · simp only [score,if_true] at t
    rw [h.map_min,h.map_min] at t
    simpa [price] using t

theorem liftHit {r : Matrix (Fin m)} {x y : A} (hit : Accepted (pull r f) x y) :
    Accepted r (f x) (f y) := by
  intro bad
  have aux {z} (p : Before r (r (f x) (f y)) (f x) z) :
      Before (pull r f) (r (f x) (f y)) x (f.symm z) := by
    induction p with
    | refl => rw [f.symm_apply_apply]; exact Before.refl _ _ _
    | @tail i j _ lt ih =>
      exact Relation.ReflTransGen.tail ih (by simpa [pull] using lt)
  apply hit
  simpa using aux bad

end OrdinalMST.Priority.Arms.Force
end
