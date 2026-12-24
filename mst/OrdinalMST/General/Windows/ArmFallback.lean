import OrdinalMST.General.Windows.TwoArms

/-!
# An empty triangle at the end of an arm

If no whole interval lies strictly between A and A+s/2, the triangle of
windows over this range is empty. This settles a branch of the deferred
one-arm estimate directly, without normalization or row comparisons.
-/

namespace OrdinalMST.Window
noncomputable section

private def tailTriangle (A Z x : ℝ) : ℝ :=
  max (Z - max A x) 0 ^ 2 / 2

/-- Empty area contributed by one strip, restricted to windows above A. -/
private theorem strip_triangle {A Z p q u : ℝ} (hp : p ≤ q)
    (h : A < q → Z ≤ u) :
    tailTriangle A Z p - tailTriangle A Z q ≤ strip p q u := by
  unfold tailTriangle
  rcases le_or_gt q A with hq | hq
  · rw [max_eq_left (hp.trans hq), max_eq_left hq, sub_self]
    exact strip_nonneg hp u
  rw [max_eq_right hq.le]
  apply le_trans _ (strip_mono hp (h hq))
  unfold strip
  have hh : max (Z-max A p) 0 ≤ max (Z-p) 0 :=
    max_le_max (sub_le_sub_left (le_max_right _ _) _) le_rfl
  linarith only [pow_le_pow_left₀ (le_max_right _ _) hh 2]

variable {V : Type*} [PseudoMetricSpace V] {F : Face V} {L A s : ℝ}

/-- No positive interval survives the cutoff. Boundary equality is
allowed at both ends, since the boundary lines have zero area. -/
theorem Ordered.no_positive (ord : Ordered F) (hL : 0 ≤ L) (hs : 0 < s)
    (ha : F.l 0 - L ≤ A) (h : ∀ i ≤ F.n, A < F.l i → A+s/2 ≤ F.r i) :
    s^2/8 ≤ F.armArea L (A+s/2) := by
  let Z := A+s/2
  let f := fun x => tailTriangle A Z x
  have head : f (F.l 0-L) - f (F.l 0) ≤ strip (F.l 0-L) (F.l 0) (min (F.l 0) Z) := by
    apply strip_triangle (by linarith)
    intro hx
    have hh : Z ≤ F.l 0 := by simpa only [ord.first] using h 0 (Nat.zero_le _) hx
    exact le_min hh le_rfl
  have core : f (F.l 0) - f (F.l F.n) ≤ F.before Z := by
    let r := fun i => min (F.r i) (min (F.l F.n) Z)
    have aux (k : ℕ) (hk : k ≤ F.n) :
        f (F.l 0) - f (F.l k) ≤ area F.l r k := by
      induction k with
      | zero => simp [area]
      | succ k ih =>
        have step : f (F.l k) - f (F.l (k+1)) ≤ strip (F.l k) (F.l (k+1)) (r (k+1)) := by
          apply strip_triangle (ord.left k (k+1) (Nat.le_succ _) hk)
          intro hx
          have hr := h (k+1) hk hx
          have hl : Z ≤ F.l F.n := by
            rw [← ord.last]
            exact hr.trans (ord.right _ _ hk le_rfl)
          exact le_min hr (le_min hl le_rfl)
        have prev := ih (Nat.le_of_succ_le hk)
        unfold area at prev ⊢
        rw [Finset.sum_range_succ]
        linarith only [prev, step]
    exact aux F.n le_rfl
  have tail : f (F.l F.n) ≤ max (Z-F.l F.n) 0 ^ 2 / 2 := by
    have hh : max (Z-max A (F.l F.n)) 0 ≤ max (Z-F.l F.n) 0 :=
      max_le_max (sub_le_sub_left (le_max_right _ _) _) le_rfl
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) hh 2)
      (by norm_num)
  have initial : f (F.l 0-L) = s^2/8 := by
    dsimp [f, tailTriangle, Z]
    rw [max_eq_left ha, max_eq_left (show 0 ≤ A+s/2-A by linarith)]
    ring
  change s^2/8 ≤ strip (F.l 0-L) (F.l 0) (min (F.l 0) Z) + F.before Z +
    max (Z-F.l F.n) 0 ^ 2/2
  linarith only [head, core, tail, initial]

end
end OrdinalMST.Window
