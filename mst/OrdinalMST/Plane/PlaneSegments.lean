import OrdinalMST.Plane.PlaneLune
import Mathlib.Analysis.Convex.StrictConvexSpace

/-! # No crossing in a strictly convex norm

At an interior point of a segment, a site as near as the nearer end
must be one of its endpoints. Equality requires some care when several
sites have the same distance.
-/
noncomputable section
namespace OrdinalMST.Plane

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

structure Inside (x y p : W) : Prop where
  left : 0 < dist x p
  right : 0 < dist y p
  line : dist x p + dist y p = dist x y

variable {x y p u v : W}

omit [NormedSpace ℝ W] in
theorem Inside.flip (h : Inside x y p) : Inside y x p :=
  ⟨h.right,h.left, by rw [add_comm,h.line,dist_comm]⟩

variable [StrictConvexSpace ℝ W]

theorem Inside.ray (h : Inside x y p) : SameRay ℝ (y - p) (p - x) := by
  apply sameRay_iff_norm_add.mpr
  rw [sub_add_sub_cancel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm,
    dist_comm p x, add_comm, h.line, dist_comm]

theorem Inside.same_side (h : Inside x y p) (k : Inside x v p) :
    dist y v = |dist y p - dist v p| := by
  have hne : p - x ≠ 0 := sub_ne_zero.mpr (dist_pos.mp h.left).symm
  have eq := (h.ray.trans k.ray.symm (fun h => (hne h).elim)).norm_sub
  rwa [sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm] at eq

theorem Inside.shorten (h : Inside x y p) (near : dist v p ≤ dist y p)
    (ne : v ≠ y) : dist x v < dist x y := by
  have tri := dist_triangle x p v
  rw [dist_comm p v] at tri
  by_contra! far
  have pos := h.right
  have line := h.line
  have k : Inside x v p := ⟨h.left, by linarith, by linarith⟩
  have hv := k.same_side h
  rw [show dist v p = dist y p by linarith, sub_self,abs_zero] at hv
  exact ne (dist_eq_zero.mp hv)

variable {V : Type*} [MetricSpace V] {B : Finset (V × V)}

theorem inside_unique (P : V → W) (iso : ∀ i j, dist (P i) (P j) = dist i j)
    (hc : Clean B) {e f : V × V} (he : e ∈ B) (hf : f ∈ B)
    (h : Inside (P e.1) (P e.2) p) (k : Inside (P f.1) (P f.2) p) : e = f := by
  have inj : Function.Injective P := fun i j eq => dist_eq_zero.mp (by rw [← iso i j,eq,dist_self])
  -- The lens condition is needed only for the other two sites.
  have lens {i j : V} (z : V) (hl : EmptyLens i j) :
      dist (P i) (P j) ≤ dist (P i) (P z) ∨ dist (P i) (P j) ≤ dist (P j) (P z) := by
    simp only [iso]
    exact hl z
  have flip {i j : V} (hl : EmptyLens i j) : EmptyLens j i := fun z => by
    rw [dist_comm j i]
    exact (hl z).symm
  have touch {i j m : V} (a : Inside (P i) (P j) p)
      (eb : EmptyLens i j) (hb : dist (P m) p ≤ min (dist (P i) p) (dist (P j) p)) :
      m = i ∨ m = j := by
    by_contra! hn
    have s := le_min_iff.mp hb
    rcases lens m eb with t|t
    · exact (a.shorten s.2 (inj.ne hn.2)).not_ge t
    · exact (a.flip.shorten s.1 (inj.ne hn.1)).not_ge (by rwa [dist_comm (P j) (P i)])
  have share {i j n : V} (a : Inside (P i) (P j) p) (b : Inside (P i) (P n) p)
      (eb : EmptyLens i j) (fb : EmptyLens i n) : j = n := by
    by_contra ne
    have eq := b.same_side a
    rcases le_total (dist (P j) p) (dist (P n) p) with le|le
    · rw [abs_of_nonneg (sub_nonneg.mpr le)] at eq
      rcases lens j fb with t|t
      · exact (b.shorten le (inj.ne ne)).not_ge t
      · linarith only [t,eq,b.line,b.left,a.right]
    · rw [abs_of_nonpos (sub_nonpos.mpr le)] at eq
      rcases lens n eb with t|t
      · exact (a.shorten le (inj.ne (Ne.symm ne))).not_ge t
      · rw [dist_comm (P j) (P n)] at t
        linarith only [t,eq,a.line,a.left,b.right]
  obtain ⟨i,j⟩ := e
  obtain ⟨m,n⟩ := f
  have ei : EmptyLens i j := hc.lens _ he
  have fm : EmptyLens m n := hc.lens _ hf
  change Inside (P i) (P j) p at h
  change Inside (P m) (P n) p at k
  have hit : i = m ∨ i = n ∨ j = m ∨ j = n := by
    rcases le_total (min (dist (P i) p) (dist (P j) p))
      (min (dist (P m) p) (dist (P n) p)) with a|a
    · rcases min_le_iff.mp a with s|s
      · rcases touch k (m := i) fm s with e|e <;> tauto
      · rcases touch k (m := j) fm s with e|e <;> tauto
    · rcases min_le_iff.mp a with s|s
      · rcases touch h (m := m) ei s with e|e <;> have := e.symm <;> tauto
      · rcases touch h (m := n) ei s with e|e <;> have := e.symm <;> tauto
  rcases hit with rfl|rfl|rfl|rfl
  · rw [share h k ei fm]
  · have eq := share h k.flip ei (flip fm)
    subst m
    exact (hc.unique _ he hf).elim
  · have eq := share h.flip k (flip ei) fm
    subst n
    exact (hc.unique _ he hf).elim
  · rw [share h.flip k.flip (flip ei) (flip fm)]

end OrdinalMST.Plane
end
