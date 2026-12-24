import OrdinalMST.Priority.Labels.Guards
import OrdinalMST.Priority.Table

/-! # Rank orders restricted to a closed set of labels

No metric is needed to test a proposed local rank order. A later pair
is available if all earlier incident pairs in its rows are already done.
Only disjoint pairs can compete.
-/
namespace OrdinalMST.Priority
variable {m n : ℕ}

def score (low : Bool) (x y : Fin m) : Fin m :=
  if low then min x y else max x y

def OpenAt (r : Fin m → Fin m → ℕ) (k : ℕ) (x y : Fin m) : Prop :=
  ∀ z, x ≠ z → r x z < r x y → r x z < k

structure Local (g : Table (Fin m)) (low : Bool) (r : Fin m → Fin m → ℕ) : Prop where
  order : Fixed r
  row : ∀ {x y z}, x ≠ y → x ≠ z →
    g.d x y < g.d x z ∨ (g.d x y = g.d x z ∧ g.tag x y < g.tag x z) →
    r x y < r x z
  choose : ∀ {a b x y}, a ≠ b → x ≠ y → r a b < r x y →
    x ≠ a → x ≠ b → y ≠ a → y ≠ b →
    OpenAt r (r a b) x y → OpenAt r (r a b) y x →
    score low a b ≤ score low x y

variable {V : Type*} [PseudoMetricSpace V] [DecidableEq V] {σ : Scan V} {e : Fin m → V}

def restricted (σ : Scan V) (e : Fin m → V) (x y : Fin m) :=
  σ.rank (e x) (e y)

omit [DecidableEq V] in
theorem restrict_order (σ : Scan V) (he : Function.Injective e) : Fixed (restricted σ e) := by
  refine ⟨fun _ _ => σ.legal.symm _ _,?_⟩
  intro i j x y a b h
  rcases σ.distinct (he.ne a) (he.ne b) h with h|h
  · exact .inl ⟨he h.1,he h.2⟩
  · exact .inr ⟨he h.1,he h.2⟩

theorem lift_accepted (he : Function.Injective e)
    (cl : Closed (Finset.univ.image e)) {u v}
    (hit : Accepted (restricted σ e) u v) : Accepted σ.rank (e u) (e v) := by
  classical
  let r := restricted σ e
  have mem (i) : e i ∈ Finset.univ.image e := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  intro bad
  have stay {z} (path : Before σ.rank (σ.rank (e u) (e v)) (e u) z) :
      ∃ t, e t = z ∧ Before r (r u v) u t := by
    induction path with
    | refl => exact ⟨u,rfl,Before.refl _ _ _⟩
    | @tail x y _ h ih =>
      obtain ⟨i,rfl,prev⟩ := ih
      by_cases hy : y ∈ Finset.univ.image e
      · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hy
        exact ⟨j,rfl,Relation.ReflTransGen.tail prev h⟩
      have ne : i ≠ v := fun eq => hit (eq ▸ prev)
      have out : e i ≠ y := fun eq => hy (eq ▸ mem i)
      have lt := σ.legal.earlier (he.ne ne) out (cl (mem i) (mem v) hy (he.ne ne))
      exact (hit (Relation.ReflTransGen.tail prev (lt.trans h))).elim
  obtain ⟨i,eq,h⟩ := stay bad
  exact hit ((he eq) ▸ h)

theorem lift_ready (he : Function.Injective e)
    (cl : Closed (Finset.univ.image e)) {x y k} (xy : x ≠ y)
    (ready : OpenAt (restricted σ e) k x y) : Ready σ.rank k (e x) (e y) := by
  classical
  have mem (i) : e i ∈ Finset.univ.image e := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  intro z ne lt
  have inside : z ∈ Finset.univ.image e := by
    by_contra h
    exact lt.not_ge (cl (mem x) (mem y) h (he.ne xy)).le
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp inside
  exact ready a (fun eq => ne (congrArg e eq)) (σ.legal.earlier ne (he.ne xy) lt)

theorem score_prefers {p : Fin n → Fin n → ℕ} {f : Fin m → Fin n} {low : Bool}
    (hp : Fixed p) (hf : Function.Injective f)
    (pat : Pattern p f True True (low = true))
    {x y a b : Fin m} (xy : x ≠ y) (ab : a ≠ b)
    (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b)
    (lt : score low x y < score low a b) :
    p (f x) (f y) < p (f a) (f b) := by
  have ordered (i j : Fin m) :
      p (f i) (f j) = p (f (min i j)) (f (max i j)) := by
    rcases le_total i j with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,hp.symm]
  rw [ordered x y,ordered a b]
  apply prefer hp hf pat
  all_goals try (simp only [min_def,max_def]; split_ifs <;> omega)
  · intro h; simpa [score,h] using lt
  · intro h; simpa [score,h] using lt

theorem local_of_scan [PseudoMetricSpace (Fin n)] {p : Fin n → Fin n → ℕ}
    {f : Fin m → Fin n} {low : Bool} {g : Table (Fin m)} {t : Table (Fin n)} {δ : ℝ}
    (hp : Fixed p) (hf : Function.Injective f)
    (pat : Pattern p f True True (low = true))
    (s : Scan (Fin n)) (run : Follows p s)
    (cl : Closed (Finset.univ.image f)) (real : Realizes t p (Finset.univ.image f) δ)
    (d : ∀ i j, t.d (f i) (f j) = g.d i j)
    (tag : ∀ i j, t.tag (f i) (f j) = g.tag i j) :
    Local g low (restricted s f) := by
  have mem (i) : f i ∈ Finset.univ.image f := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  refine ⟨restrict_order s hf,?_,?_⟩
  · intro x y z xy xz h
    apply s.legal.earlier (hf.ne xy) (hf.ne xz)
    exact real.row (mem _) (mem _) (mem _) (hf.ne xy) (hf.ne xz)
      (key_lt (by rw [d,d,tag,tag]; exact h))
  · intro a b x y ab xy ht xa xb ya yb rx ry
    have win := run (hf.ne ab) (hf.ne xy) ht
      (lift_ready hf cl xy rx) (lift_ready hf cl xy.symm ry)
    exact le_of_not_gt fun bad => (score_prefers hp hf pat xy ab xa xb ya yb bad).not_ge win

end OrdinalMST.Priority
