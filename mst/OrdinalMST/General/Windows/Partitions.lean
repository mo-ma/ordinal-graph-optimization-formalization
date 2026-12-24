import OrdinalMST.General.Windows.Exchange

/-!
# Compatible finite partitions for an actual arm

The only comparisons involving the column coordinate are against
rⱼ + cⱼ and ℓₖ. A finite mesh through these values makes the envelope
constant on each open segment. At most one further subdivision per
segment resolves the diagonal clip. The row partition can then include
all the required breakpoints, as well as any prescribed finite list.
-/

noncomputable section
namespace OrdinalMST.Balance

/-- A step function on the open cells of a mesh. Its value belongs
to the vertical domain and does not exceed the column coordinate. -/
def StepOn (l r : ℝ) (F : ℝ → ℝ) : {a b : ℝ} → Mesh a b → Prop
  | a, b, .segment _ =>
      ∃ c, l ≤ c ∧ c ≤ a ∧ b ≤ r ∧ ∀ x, a < x → x < b → F x = c
  | _, _, .split X Y => StepOn l r F X ∧ StepOn l r F Y

variable {l r a b z : ℝ} {F : ℝ → ℝ}

/-- Refine a step partition at the clip transitions. Return a finite
list of sufficient row cuts as well as the refined column mesh. -/
theorem refine_steps (z : ℝ) (X : Mesh a b) (h : StepOn l r F X) :
    ∃ (X' : Mesh a b) (ks : List ℝ), (∀ t, X.Cut t → X'.Cut t) ∧
      ∀ Y : Mesh l r, (∀ t ∈ ks, Y.Cut t) → Compatible z F X' Y := by
  induction X with
  | @segment i j hij =>
    obtain ⟨c, hlc, hci, hjr, hf⟩ := h
    by_cases hcut : c+z ≤ i ∨ j ≤ c+z
    · refine ⟨Mesh.segment hij, [c, i, i-z, j, j-z], fun _ ht => ht, ?_⟩
      intro Y hy
      exact ⟨c, hlc, hci, hjr, hf, hcut, hy _ (by simp), hy _ (by simp),
        hy _ (by simp), hy _ (by simp), hy _ (by simp)⟩
    · have hi := lt_of_not_ge (fun h => hcut (Or.inl h))
      have hj := lt_of_not_ge (fun h => hcut (Or.inr h))
      refine ⟨Mesh.split (Mesh.segment hi.le) (Mesh.segment hj.le),
        [c, i, i-z, j, j-z, c+z, c+z-z], ?_, ?_⟩
      · intro t ht
        change t ≤ i ∨ j ≤ t at ht
        exact ⟨ht.imp_right (fun h => hj.le.trans h), ht.imp_left (fun h => h.trans hi.le)⟩
      · intro Y hy
        constructor
        · exact ⟨c, hlc, hci, hj.le.trans hjr,
            (fun x h₁ h₂ => hf x h₁ (h₂.trans hj)), Or.inr le_rfl,
            hy _ (by simp), hy _ (by simp), hy _ (by simp), hy _ (by simp), hy _ (by simp)⟩
        · exact ⟨c, hlc, hci.trans hi.le, hjr,
            (fun x h₁ h₂ => hf x (hi.trans h₁) h₂), Or.inl le_rfl,
            hy _ (by simp), hy _ (by simp), hy _ (by simp), hy _ (by simp), hy _ (by simp)⟩
  | split X Y hx hy =>
    obtain ⟨X', ks, hc, hx'⟩ := hx h.1
    obtain ⟨Y', js, hd, hy'⟩ := hy h.2
    refine ⟨Mesh.split X' Y', ks ++ js, fun t ht => ⟨hc t ht.1, hd t ht.2⟩, ?_⟩
    intro Z hz
    exact ⟨hx' Z (fun t h₁ => hz t (List.mem_append.mpr (Or.inl h₁))),
      hy' Z (fun t h₁ => hz t (List.mem_append.mpr (Or.inr h₁)))⟩

end OrdinalMST.Balance

namespace OrdinalMST.Window.Arm
open OrdinalMST.Balance

variable {V : Type*} [PseudoMetricSpace V] {i j z U x : ℝ}

/-- A superset of the finite set of column breakpoints. -/
def breaks (a : Arm V) : List ℝ :=
  (List.range (a.n+1)).map (fun j => a.r j + a.c (a.site j)) ++
  (List.range (a.n+1)).map a.l

theorem env_bounds (a : Arm V) (z U : ℝ) (hx : a.o ≤ x) :
    a.o ≤ a.env z U x ∧ a.env z U x ≤ x := by
  refine ⟨le_csSup (a.positions_bdd _ _ _) (Or.inl rfl), ?_⟩
  apply csSup_le (a.positions_nonempty _ _ _)
  rintro p (he | ⟨k, hk, _, _, hp, hc, _⟩)
  · exact he.trans_le hx
  · linarith only [hp, a.ord.valid k hk.1, a.nn (a.site k), hc]

private theorem env_const (a : Arm V) (z U : ℝ)
    (cuts : ∀ t ∈ a.breaks, t ≤ i ∨ j ≤ t)
    {x y : ℝ} (hxi : i < x) (hxj : x < j) (hyi : i < y) (hyj : y < j) :
    a.env z U x = a.env z U y := by
  have same : ∀ t ∈ a.breaks, t < x ↔ t < y := by
    intro t ht
    rcases cuts t ht with hl | hr
    · exact iff_of_true (hl.trans_lt hxi) (hl.trans_lt hyi)
    · exact iff_of_false (not_lt.mpr (hxj.le.trans hr)) (not_lt.mpr (hyj.le.trans hr))
  have base : ∀ k, a.Keep k → a.r k + a.c (a.site k) ∈ a.breaks := by
    intro k hk
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr
      ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk.1), rfl⟩))
  have raised : ∀ k, a.Keep k → a.l k ∈ a.breaks := by
    intro k hk
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr
      ⟨k, List.mem_range.mpr (Nat.lt_succ_of_le hk.1), rfl⟩))
  unfold env
  apply congrArg sSup
  ext p
  constructor
  · rintro (he | ⟨k, hk, h₁, h₂, h₃, h₄, h₅⟩)
    · exact Or.inl he
    exact Or.inr ⟨k, hk, h₁, h₂, h₃, (same _ (base k hk)).mp h₄,
      fun m hm => (same _ (raised m hm.1)).mp (h₅ m hm)⟩
  · rintro (he | ⟨k, hk, h₁, h₂, h₃, h₄, h₅⟩)
    · exact Or.inl he
    exact Or.inr ⟨k, hk, h₁, h₂, h₃, (same _ (base k hk)).mpr h₄,
      fun m hm => (same _ (raised m hm.1)).mpr (h₅ m hm)⟩

theorem env_steps (a : Arm V) (z U : ℝ) (X : Mesh i j)
    (hi : a.o ≤ i) (hj : j ≤ 1) (cuts : ∀ t ∈ a.breaks, X.Cut t) :
    StepOn a.o 1 (a.env z U) X := by
  induction X with
  | @segment i j hij =>
    rcases eq_or_lt_of_le hij with heq | hlt
    · exact ⟨i, hi, le_rfl, hj, fun x h₁ h₂ => False.elim (by linarith)⟩
    have hm : i < (i+j)/2 := by linarith
    have hm' : (i+j)/2 < j := by linarith
    refine ⟨a.env z U ((i+j)/2), (a.env_bounds z U (hi.trans hm.le)).1, ?_, hj,
      fun x h₁ h₂ => a.env_const z U cuts h₁ h₂ hm hm'⟩
    by_contra! hbad
    obtain ⟨x, h₁, h₂⟩ := exists_between (lt_min hlt hbad)
    obtain ⟨h₃, h₄⟩ := lt_min_iff.mp h₂
    rw [← a.env_const z U cuts h₁ h₃ hm hm'] at h₄
    exact (not_le_of_gt h₄) (a.env_bounds z U (hi.trans h₁.le)).2
  | split X Y hx hy =>
    exact ⟨hx hi (Y.ordered.trans hj) (fun t ht => (cuts t ht).1),
      hy (hi.trans X.ordered) hj (fun t ht => (cuts t ht).2)⟩

/-- Compatible meshes exist even with arbitrary additional finite
lists of breakpoints prescribed for the two axes. -/
theorem exists_compatible (a : Arm V) (z U : ℝ) (ks js : List ℝ) :
    ∃ X Y : Mesh a.o 1, Compatible z (a.env z U) X Y ∧
      (∀ t ∈ ks, X.Cut t) ∧ (∀ t ∈ js, Y.Cut t) := by
  have hr : a.o ≤ 1 := a.anchor.trans zero_le_one
  obtain ⟨X, hX⟩ := Mesh.exists_cut (ks ++ a.breaks) hr
  have hs := a.env_steps z U X le_rfl le_rfl
    (fun t ht => hX t (List.mem_append.mpr (Or.inr ht)))
  obtain ⟨X', ts, hx, hxy⟩ := refine_steps z X hs
  obtain ⟨Y, hY⟩ := Mesh.exists_cut (js ++ ts) hr
  exact ⟨X', Y, hxy Y (fun t ht => hY t (List.mem_append.mpr (Or.inr ht))),
    (fun t ht => hx t (hX t (List.mem_append.mpr (Or.inl ht)))),
    (fun t ht => hY t (List.mem_append.mpr (Or.inl ht)))⟩

/-- For every arm, vertical and horizontal clipped slice sums can be
matched exactly while respecting the specified extra cuts. -/
theorem exists_exchange (a : Arm V) (z U : ℝ) (hz : 0 ≤ z) (ks js : List ℝ) :
    ∃ X Y : Mesh a.o 1, (∀ t ∈ ks, X.Cut t) ∧ (∀ t ∈ js, Y.Cut t) ∧
      X.eval (fun x => min (x - a.env z U x) z) =
        Y.eval (fun y => min (a.horiz z U y) z) := by
  obtain ⟨X, Y, hc, hx, hy⟩ := a.exists_compatible z U ks js
  exact ⟨X, Y, hx, hy, a.exchange z U X Y hz hc⟩

end OrdinalMST.Window.Arm
end
