import OrdinalMaxCut
import Machine65

/-! Quartic polarization and reduction to the 70 ordered controls on a simplex. -/

set_option autoImplicit false
noncomputable section
namespace OrdinalMaxCut.Blocks
open Finset

abbrev Vertex65 := (Block → ℝ) × (Fin 7 → ℝ)

def rad (e : ℝ) (i : Block) : Fin 7 :=
  if e = 1 then (if i.1 then 0 else 1) else (if i.1 then 2 else 3)

def X (i j : Block) (u v : Vertex65) : ℝ :=
  u.1 i * v.1 j + v.1 i * u.1 j

def Y (e : ℝ) (i j : Block) (w z : Vertex65) : ℝ :=
  2 * (h i + h j - 2*h i*h j - 42/65*(if i.1 = j.1 then 0 else 1)) -
  k i * (w.2 (idx i j) + z.2 (idx i j)) - k j * (w.2 (idx j i) + z.2 (idx j i)) +
  (e - L w.1 kA) * z.2 (tag i j) + (e - L z.1 kA) * w.2 (tag i j)

def pairForm (e : ℝ) (D : Block → Block → ℝ) (r : Block → ℝ)
    (u v w z : Vertex65) : ℝ :=
  (∑ i, ∑ j, X i j u v * Y e i j w z * D i j) +
    ∑ i, 4 * (u.1 i * v.2 (rad e i) + v.1 i * u.2 (rad e i)) * r i

def polar65 (e : ℝ) (D : Block → Block → ℝ) (r : Block → ℝ)
    (a b c d : Vertex65) : ℝ :=
  pairForm e D r a b c d + pairForm e D r a c b d + pairForm e D r a d b c +
  pairForm e D r b c a d + pairForm e D r b d a c + pairForm e D r c d a b

end OrdinalMaxCut.Blocks
end

/-! Quartic polarization and reduction to the 70 ordered controls on a simplex. -/

set_option autoImplicit false
noncomputable section
namespace OrdinalMaxCut.Blocks
open Finset

/-- Adjacent swaps reduce the nonnegativity test to weakly increasing tuples. -/
private theorem sorted_controls {I : Type} [LinearOrder I] (f : I → I → I → I → ℝ)
    (s₁ : ∀ a b c d, f a b c d = f b a c d)
    (s₂ : ∀ a b c d, f a b c d = f a c b d)
    (s₃ : ∀ a b c d, f a b c d = f a b d c)
    (h : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → 0 ≤ f a b c d) :
    ∀ a b c d, 0 ≤ f a b c d := by
  have tail3 (a b c d : I) (hbc : b ≤ c) (hcd : c ≤ d) : 0 ≤ f a b c d := by
    rcases le_total a b with hab | hba
    · exact h a b c d hab hbc hcd
    rw [s₁]
    rcases le_total a c with hac | hca
    · exact h b a c d hba hac hcd
    rw [s₂]
    rcases le_total a d with had | hda
    · exact h b c a d hbc hca had
    rw [s₃]
    exact h b c d a hbc hcd hda
  have tail2 (a b c d : I) (hcd : c ≤ d) : 0 ≤ f a b c d := by
    rcases le_total b c with hbc | hcb
    · exact tail3 a b c d hbc hcd
    rw [s₂]
    rcases le_total b d with hbd | hdb
    · exact tail3 a c b d hcb hbd
    rw [s₃]
    exact tail3 a c d b hcd hdb
  intro a b c d
  rcases le_total c d with hcd | hdc
  · exact tail2 a b c d hcd
  rw [s₃]
  exact tail2 a b d c hdc

/-- Nonnegativity propagates from vertex tuples by mixing one slot at a time.
Symmetry lets us use only the affine identity in the first slot. -/
private theorem mix_controls {T : Type} (f : T → T → T → T → ℝ)
    (s₁ : ∀ a b c d, f a b c d = f b a c d)
    (s₂ : ∀ a b c d, f a b c d = f a c b d)
    (s₃ : ∀ a b c d, f a b c d = f a b d c)
    (x : Fin 5 → T) (w : Fin 5 → ℝ) (y : T)
    (hw : ∀ i, 0 ≤ w i)
    (hlin : ∀ b c d, f y b c d = ∑ i, w i * f (x i) b c d)
    (h : ∀ i j k l : Fin 5, i ≤ j → j ≤ k → k ≤ l → 0 ≤ f (x i) (x j) (x k) (x l)) :
    0 ≤ f y y y y := by
  have all := sorted_controls (fun i j k l => f (x i) (x j) (x k) (x l))
    (fun _ _ _ _ => s₁ _ _ _ _) (fun _ _ _ _ => s₂ _ _ _ _)
    (fun _ _ _ _ => s₃ _ _ _ _) h
  have next_slot (b c d : T) (hs : ∀ i, 0 ≤ f (x i) b c d) : 0 ≤ f y b c d := by
    rw [hlin]
    exact sum_nonneg fun i _ => mul_nonneg (hw i) (hs i)
  apply next_slot
  intro i
  rw [s₁]
  apply next_slot
  intro j
  rw [s₂, s₁]
  apply next_slot
  intro k
  rw [s₃, s₂, s₁]
  exact next_slot _ _ _ fun l => all l k j i

section Symmetry
variable (e : ℝ) (D : Block → Block → ℝ) (r : Block → ℝ)

private theorem pair_first (a b c d : Vertex65) :
    pairForm e D r a b c d = pairForm e D r b a c d := by
  unfold pairForm X
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [add_comm]
  · refine sum_congr rfl fun i _ => ?_
    rw [add_comm]

private theorem pair_last (a b c d : Vertex65) :
    pairForm e D r a b c d = pairForm e D r a b d c := by
  have y (i j : Block) : Y e i j c d = Y e i j d c := by
    unfold Y
    rw [add_comm (c.2 (idx i j)), add_comm (c.2 (idx j i))]
    ac_rfl
  simp only [pairForm, y]

theorem swap_first (a b c d : Vertex65) :
    polar65 e D r a b c d = polar65 e D r b a c d := by
  unfold polar65
  rw [pair_first e D r a b c d, pair_last e D r c d a b]
  ac_rfl

theorem swap_middle (a b c d : Vertex65) :
    polar65 e D r a b c d = polar65 e D r a c b d := by
  unfold polar65
  rw [pair_last e D r a d b c, pair_first e D r b c a d]
  ac_rfl

theorem swap_last (a b c d : Vertex65) :
    polar65 e D r a b c d = polar65 e D r a b d c := by
  unfold polar65
  rw [pair_last e D r a b c d, pair_first e D r c d a b]
  ac_rfl

end Symmetry

/-- The same barycentric coordinates interpolate the block masses and the seven
comparison coefficients. -/
private def mixed (v : Fin 5 → Vertex65) (t : Fin 5 → ℝ) : Vertex65 :=
  (fun s => ∑ i, t i * (v i).1 s, fun f => ∑ i, t i * (v i).2 f)

private def Aff (v : Fin 5 → Vertex65) (t : Fin 5 → ℝ) (f : Vertex65 → ℝ) : Prop :=
  f (mixed v t) = ∑ i, t i * f (v i)

section Affinity
variable {v : Fin 5 → Vertex65} {t : Fin 5 → ℝ} {f g : Vertex65 → ℝ}

private theorem Aff.const (ht : ∑ i, t i = 1) (a : ℝ) : Aff v t (fun _ => a) := by
  unfold Aff
  rw [← sum_mul, ht, one_mul]

private theorem Aff.add (hf : Aff v t f) (hg : Aff v t g) :
    Aff v t (fun x => f x + g x) := by
  unfold Aff at *
  simp only [hf, hg, mul_add, sum_add_distrib]

private theorem Aff.sub (hf : Aff v t f) (hg : Aff v t g) :
    Aff v t (fun x => f x - g x) := by
  unfold Aff at *
  simp only [hf, hg, mul_sub, sum_sub_distrib]

private theorem Aff.left (a : ℝ) (hf : Aff v t f) :
    Aff v t (fun x => a * f x) := by
  unfold Aff at *
  dsimp only
  rw [hf, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem Aff.right (hf : Aff v t f) (a : ℝ) :
    Aff v t (fun x => f x * a) := by
  unfold Aff at *
  dsimp only
  rw [hf, sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

private theorem Aff.sum' {I : Type} [Fintype I] {F : Vertex65 → I → ℝ}
    (hF : ∀ i, Aff v t (fun x => F x i)) : Aff v t (fun x => ∑ i, F x i) := by
  unfold Aff at *
  simp only [hF, mul_sum]
  exact sum_comm

private theorem Aff.mass' (i : Block) : Aff v t (fun x => x.1 i) := rfl
private theorem Aff.coef (f : Fin 7) : Aff v t (fun x => x.2 f) := rfl

private theorem Aff.drift (ht : ∑ i, t i = 1) (e : ℝ) : Aff v t (fun x => e - L x.1 kA) := by
  unfold L
  apply Aff.sub (Aff.const ht e)
  apply Aff.sum'
  intro i
  exact Aff.left _ (Aff.mass' i)

private theorem Aff.xterm (i j : Block) (b : Vertex65) : Aff v t (fun a => X i j a b) :=
  Aff.add ((Aff.mass' i).right _) (Aff.left _ (Aff.mass' j))

private theorem Aff.yterm (ht : ∑ i, t i = 1) (e : ℝ) (i j : Block) (d : Vertex65) :
    Aff v t (fun c => Y e i j c d) := by
  unfold Y
  apply Aff.add
  · apply Aff.add
    · apply Aff.sub
      · apply Aff.sub
        · exact Aff.const ht _
        · exact Aff.left _ (Aff.add (Aff.coef _) (Aff.const ht _))
      · exact Aff.left _ (Aff.add (Aff.coef _) (Aff.const ht _))
    · exact Aff.right (Aff.drift ht e) _
  · exact Aff.left _ (Aff.coef _)

private theorem Aff.pair₁ (e : ℝ) (D : Block → Block → ℝ) (r : Block → ℝ)
    (b c d : Vertex65) : Aff v t (fun a => pairForm e D r a b c d) := by
  unfold pairForm
  apply Aff.add
  · apply Aff.sum'
    intro i
    apply Aff.sum'
    intro j
    exact ((Aff.xterm i j b).right _).right _
  · apply Aff.sum'
    intro i
    exact Aff.right (Aff.left _ (Aff.add ((Aff.mass' i).right _) (Aff.left _ (Aff.coef _)))) _

private theorem Aff.pair₃ (ht : ∑ i, t i = 1) (e : ℝ) (D : Block → Block → ℝ) (r : Block → ℝ)
    (a b d : Vertex65) : Aff v t (fun c => pairForm e D r a b c d) := by
  unfold pairForm
  apply Aff.add
  · apply Aff.sum'
    intro i
    apply Aff.sum'
    intro j
    exact (Aff.left _ (Aff.yterm ht e i j d)).right _
  · exact Aff.const ht _

private theorem Aff.polar (ht : ∑ i, t i = 1) (e : ℝ) (D : Block → Block → ℝ) (r : Block → ℝ)
    (b c d : Vertex65) : Aff v t (fun a => polar65 e D r a b c d) := by
  unfold polar65
  exact (((((Aff.pair₁ e D r b c d).add (Aff.pair₁ e D r c b d)).add
    (Aff.pair₁ e D r d b c)).add (Aff.pair₃ ht e D r b c d)).add
    (Aff.pair₃ ht e D r b d c)).add (Aff.pair₃ ht e D r c d b)

end Affinity

section Diagonal

/-- Break the original comparison into one contribution per directed pair
and one per radius. The directed terms make the factor of two explicit. -/
private def edgeValue (e : ℝ) (D : Block → Block → ℝ) (a : Vertex65) (i j : Block) : ℝ :=
  let term (u v : Block → ℝ) := (u i * a.1 i) * (v j * a.1 j) * D i j
  term h bar - 42/65 * term A B -
    (a.2 0 * term kA A + a.2 1 * term kA B + a.2 2 * term kB A + a.2 3 * term kB B) +
    (e - L a.1 kA) * (a.2 4 * (term A A / 2) + a.2 5 * (term B B / 2) + a.2 6 * term A B)

private def radialValue (e : ℝ) (r : Block → ℝ) (a : Vertex65) (i : Block) : ℝ :=
  a.2 0 * e * (A i * a.1 i * r i) + a.2 1 * e * (B i * a.1 i * r i) +
  a.2 2 * (1-e) * (A i * a.1 i * r i) + a.2 3 * (1-e) * (B i * a.1 i * r i)

private theorem decomposition (e : ℝ) (D : Block → Block → ℝ) (r : Block → ℝ) (a : Vertex65) :
    comparison 1 a.2 e a.1 D r =
      (∑ i, ∑ j, edgeValue e D a i j) + ∑ i, radialValue e r a i := by
  simp only [comparison, edgeValue, radialValue, R, M, sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← sum_mul, div_eq_mul_inv, one_mul]
  ring

private theorem radial_diagonal (e : ℝ) (r : Block → ℝ) (he : e = 0 ∨ e = 1)
    (a : Vertex65) (i : Block) :
    4 * (a.1 i * a.2 (rad e i) + a.1 i * a.2 (rad e i)) * r i = 8 * radialValue e r a i := by
  rcases he with rfl | rfl <;> cases hi : i.1 <;>
    norm_num [rad, radialValue, A, B, hi] <;> ring

set_option maxHeartbeats 800000 in
private theorem edge_diagonal (e : ℝ) (D : Block → Block → ℝ) (hs : ∀ i j, D i j = D j i)
    (a : Vertex65) (i j : Block) :
    X i j a a * Y e i j a a * D i j =
      4 * (edgeValue e D a i j + edgeValue e D a j i) := by
  unfold edgeValue
  rw [hs j i]
  cases hi : i.1 <;> cases hj : j.1 <;>
    simp [X, Y, A, B, kA, kB, bar, tag, idx, hi, hj] <;> ring

private theorem pair_diagonal (e : ℝ) (D : Block → Block → ℝ) (r : Block → ℝ)
    (he : e = 0 ∨ e = 1) (hs : ∀ i j, D i j = D j i) (a : Vertex65) :
    pairForm e D r a a a a = 8 * comparison 1 a.2 e a.1 D r := by
  rw [decomposition]
  simp only [pairForm, edge_diagonal e D hs, radial_diagonal e r he, ← mul_sum,
    sum_add_distrib]
  rw [show (∑ i, ∑ j, edgeValue e D a j i) = (∑ i, ∑ j, edgeValue e D a i j) from sum_comm]
  ring

/-- There are six choices of a distinguished pair. Each contributes eight
copies of the original comparison when all four vertices coincide. -/
theorem polar_diagonal (e : ℝ) (D : Block → Block → ℝ) (r : Block → ℝ)
    (he : e = 0 ∨ e = 1) (hs : ∀ i j, D i j = D j i) (a : Vertex65) :
    polar65 e D r a a a a = 48 * comparison 1 a.2 e a.1 D r := by
  unfold polar65
  rw [pair_diagonal e D r he hs]
  ring

end Diagonal

/-- The 70 ordered controls suffice for all convex combinations of the
five vertices. The affine interpolation of the seven coefficients uses
exactly the same weights as the block masses. -/
theorem polar_sound (e : ℝ) (D : Block → Block → ℝ) (r : Block → ℝ)
    (he : e = 0 ∨ e = 1) (hs : ∀ i j, D i j = D j i)
    (v : Fin 5 → Vertex65) (t : Fin 5 → ℝ) (ht : ∀ i, 0 ≤ t i) (ht1 : ∑ i, t i = 1)
    (hp : ∀ i j k l : Fin 5, i ≤ j → j ≤ k → k ≤ l →
      0 ≤ polar65 e D r (v i) (v j) (v k) (v l)) :
    0 ≤ comparison 1 (fun f => ∑ i, t i * (v i).2 f) e (fun s => ∑ i, t i * (v i).1 s) D r := by
  have hc := mix_controls (polar65 e D r) (swap_first e D r) (swap_middle e D r)
    (swap_last e D r) v t (mixed v t) ht
    (fun b c d => Aff.polar (v := v) ht1 e D r b c d) hp
  rw [polar_diagonal e D r he hs] at hc
  exact nonneg_of_mul_nonneg_right hc (by norm_num : (0 : ℝ) < 48)

end OrdinalMaxCut.Blocks
end

/-!
# Certifying a cover by simplices

A fifth coordinate expresses the unallocated mass. Each slab becomes a box
in five coordinates intersected with the fixed-sum hyperplane. We recursively
cone over all opposite faces, retaining only roots containing the apex. The
choice of apex is executable and its feasibility is checked at every node.
-/

set_option autoImplicit false
namespace OrdinalMaxCut.Blocks

def covers65 (lo hi : ℕ) (roots : List (Fin 5 → Fin 4 → ℕ)) : Prop :=
  ∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ tau65 i) →
    (lo : ℝ) / S65 ≤ ∑ i, x i → (∑ i, x i) ≤ (hi : ℝ) / S65 →
    ∃ R ∈ roots, ∃ t : Fin 5 → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
      ∀ j, x j = ∑ i, t i * ((R i j : ℝ) / S65)

namespace Cover

abbrev Root := Fin 5 → Fin 4 → ℕ
abbrev Vec := Fin 5 → ℕ
abbrev Pt := Fin 5 → ℝ
abbrev Plane := Bool × Fin 5

structure Box where
  lo : Vec
  hi : Vec

def initial (lo hi : ℕ) : Box :=
  ⟨![0, 0, 0, 0, S65 - hi],
    ![19734 * 2^22, 27690 * 2^22, 22678 * 2^22, 54698 * 2^22, S65 - lo]⟩

def empty (b : Box) : Prop := S65 < ∑ i, b.lo i ∨ (∑ i, b.hi i) < S65
instance (b : Box) : Decidable (empty b) := by unfold empty; infer_instance

/-- Greedily fill from the last coordinate. No correctness property of the
heuristic is assumed by the validator. -/
def origin (b : Box) (i : Fin 5) : ℕ :=
  b.lo i + min (b.hi i - b.lo i) (S65 - (∑ j, b.lo j) -
    ∑ j, if i < j then b.hi j - b.lo j else 0)

def side (b : Box) (p : Plane) (o : Vec) : Prop :=
  if p.1 then o p.2 < b.hi p.2 else b.lo p.2 < o p.2
instance (b : Box) (p : Plane) (o : Vec) : Decidable (side b p o) := by
  unfold side
  split <;> infer_instance

def face (b : Box) (p : Plane) : Box :=
  if p.1 then ⟨fun i => if i = p.2 then b.hi i else b.lo i, b.hi⟩
  else ⟨b.lo, fun i => if i = p.2 then b.lo i else b.hi i⟩

def good (b : Box) (o : Vec) : Prop :=
  (∑ i, o i) = S65 ∧ ∀ i, b.lo i ≤ o i ∧ o i ≤ b.hi i
instance (b : Box) (o : Vec) : Decidable (good b o) := by unfold good; infer_instance

def has (o : Vec) (r : Root) : Bool := decide (∃ i, ∀ j, r i j = o j.castSucc)

/-- Five levels suffice in the supplied triangulations. A branch that
exceeds this limit is rejected unless its box is empty. -/
def check : ℕ → Box → List Root → Bool
  | 0, b, _ => decide (empty b)
  | n+1, b, rs =>
    let o := origin b
    let keep := rs.filter (has o)
    decide (empty b) || (decide (good b o) && !keep.isEmpty &&
      decide (∀ p : Plane, side b p o → check n (face b p) keep = true))

end Cover
open Cover

def coverCheck (lo hi : ℕ) (roots : List (Fin 5 → Fin 4 → ℕ)) : Bool :=
  decide (lo ≤ hi ∧ hi ≤ S65) && check 5 (initial lo hi) roots

noncomputable section
namespace Cover

def real (o : Vec) : Pt := fun i => (o i : ℝ)

def inside (b : Box) (x : Pt) : Prop :=
  (∑ i, x i) = (S65 : ℝ) ∧ ∀ i, b.lo i ≤ x i ∧ x i ≤ b.hi i

lemma to_real {b : Box} {o : Vec} (ho : good b o) : inside b (real o) := by
  constructor
  · change (∑ i, (o i : ℝ)) = (S65 : ℝ)
    rw [← Nat.cast_sum, ho.1]
  · intro i
    unfold real
    exact_mod_cast ho.2 i

lemma inhabited_box {b : Box} {x : Pt} (hx : inside b x) : ¬ empty b := by
  have h₁ : (∑ i, (b.lo i : ℝ)) ≤ ∑ i, x i := Finset.sum_le_sum fun i _ => (hx.2 i).1
  have h₂ : (∑ i, x i) ≤ ∑ i, (b.hi i : ℝ) := Finset.sum_le_sum fun i _ => (hx.2 i).2
  rw [hx.1, ← Nat.cast_sum] at h₁ h₂
  exact fun h => h.elim (not_lt_of_ge (by exact_mod_cast h₁))
    (not_lt_of_ge (by exact_mod_cast h₂))

def slack (b : Box) (x : Pt) (p : Plane) : ℝ :=
  if p.1 then (b.hi p.2 : ℝ) - x p.2 else x p.2 - (b.lo p.2 : ℝ)

lemma slack_nn {b : Box} {x : Pt} (hx : inside b x) (p : Plane) : 0 ≤ slack b x p := by
  unfold slack
  split
  · exact sub_nonneg.mpr (hx.2 p.2).2
  · exact sub_nonneg.mpr (hx.2 p.2).1

lemma pos_side {b : Box} {o : Vec} {p : Plane} (hp : 0 < slack b (real o) p) :
    side b p o := by
  unfold side
  unfold slack real at hp
  split at hp <;> simp_all only [if_true, if_false, Bool.false_eq_true, sub_pos, Nat.cast_lt]

lemma hit_face {b : Box} {x : Pt} {p : Plane}
    (hm : (∑ i, x i) = (S65 : ℝ)) (hs : ∀ q, 0 ≤ slack b x q) (hp : slack b x p = 0) :
    inside (face b p) x := by
  refine ⟨hm, ?_⟩
  intro i
  have hl : (b.lo i : ℝ) ≤ x i := sub_nonneg.mp (hs (false,i))
  have hu : x i ≤ (b.hi i : ℝ) := sub_nonneg.mp (hs (true,i))
  unfold face
  unfold slack at hp
  split at hp <;> rename_i ht <;> simp only [ht, if_true, if_false]
  · by_cases h : i = p.2
    · subst i
      simp [sub_eq_zero.mp hp]
    · simpa [h] using And.intro hl hu
  · by_cases h : i = p.2
    · subst i
      simp [sub_eq_zero.mp hp]
    · simpa [h] using And.intro hl hu

lemma less_slack (b : Box) {o x : Pt} (hne : x ≠ o) :
    ∃ p, slack b x p < slack b o p := by
  by_contra! h
  apply hne
  funext i
  have hl : o i - (b.lo i : ℝ) ≤ x i - (b.lo i : ℝ) := h (false,i)
  have hu : (b.hi i : ℝ) - o i ≤ (b.hi i : ℝ) - x i := h (true,i)
  linarith

/-- Extend the ray from o through x until the first opposite face. The
largest relative drop in slack determines the interpolation weight. -/
lemma extend_ray {b : Box} {o : Vec} {x : Pt} (ho : good b o) (hx : inside b x)
    (hne : x ≠ real o) : ∃ (p : Plane) (y : Pt) (t : ℝ),
    side b p o ∧ inside (face b p) y ∧ 0 ≤ t ∧ t ≤ 1 ∧
    ∀ i, x i = (1-t) * real o i + t * y i := by
  have ho' := to_real ho
  let u := slack b (real o)
  let v := slack b x
  have hu (q : Plane) : 0 ≤ u q := slack_nn ho' q
  have hv (q : Plane) : 0 ≤ v q := slack_nn hx q
  let drop := fun q => (u q - v q) / u q
  obtain ⟨p, _, hmax⟩ := Finset.exists_max_image Finset.univ drop Finset.univ_nonempty
  let t := drop p
  have ht : 0 < t := by
    obtain ⟨q,hq⟩ := less_slack b hne
    exact lt_of_lt_of_le (div_pos (sub_pos.mpr hq) ((hv q).trans_lt hq))
      (hmax q (Finset.mem_univ _))
  have hp : 0 < u p := by
    refine (hu p).lt_of_ne ?_
    intro heq
    change 0 < (u p - v p) / u p at ht
    simp [← heq] at ht
  have ht' : t ≤ 1 := (div_le_iff₀ hp).mpr (by linarith [hv p])
  let y : Pt := fun i => (x i - (1-t) * real o i) / t
  have line_eq (i : Fin 5) : x i = (1-t) * real o i + t * y i := by
    unfold y
    rw [mul_div_cancel₀ _ ht.ne']
    ring
  have hm : (∑ i, y i) = (S65 : ℝ) := by
    have h : (∑ i, x i) = (1-t) * (∑ i, real o i) + t * (∑ i, y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => line_eq i
    rw [hx.1, ho'.1] at h
    exact mul_left_cancel₀ ht.ne' (by linarith)
  have he (q : Plane) : v q = (1-t) * u q + t * slack b y q := by
    unfold u v slack
    split <;> linarith only [line_eq q.2]
  have hs (q : Plane) : 0 ≤ slack b y q := by
    apply nonneg_of_mul_nonneg_right _ ht
    rcases (hu q).eq_or_lt with hzero | hpos
    · have h := he q
      rw [← hzero] at h
      linarith only [hv q, h]
    · have hh : u q - v q ≤ t * u q :=
        (div_le_iff₀ hpos).mp (hmax q (Finset.mem_univ _))
      linarith only [he q, hh]
  have hit : slack b y p = 0 := by
    have ht₀ : t * u p = u p - v p := div_mul_cancel₀ _ hp.ne'
    exact mul_left_cancel₀ ht.ne' (by linarith only [he p, ht₀])
  exact ⟨p, y, t, pos_side hp, hit_face hm hs hit, ht.le, ht', line_eq⟩

/-- It suffices to represent the first four coordinates. -/
def hull (r : Root) (x : Pt) : Prop :=
  ∃ t : Fin 5 → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
    ∀ j : Fin 4, x j.castSucc = ∑ i, t i * (r i j : ℝ)

lemma vertex {r : Root} {o : Vec} (h : has o r = true) : hull r (real o) := by
  obtain ⟨i,hi⟩ := of_decide_eq_true h
  refine ⟨fun k => if k = i then 1 else 0, ?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = i <;> simp [hk]
  · simp
  · intro j
    simp [ite_mul, hi j, real]

lemma on_segment {r : Root} {o y x : Pt} {t : ℝ} (ho : hull r o) (hy : hull r y)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : ∀ i, x i = (1-t) * o i + t * y i) : hull r x := by
  obtain ⟨a,ha,ha',ha''⟩ := ho
  obtain ⟨b,hb,hb',hb''⟩ := hy
  refine ⟨fun i => (1-t) * a i + t * b i, ?_, ?_, ?_⟩
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht') (ha i)) (mul_nonneg ht (hb i))
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha', hb']
    ring
  · intro j
    rw [he, ha'', hb'', Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- Every nonempty accepted box is contained in the union of its roots. -/
theorem check_sound {n : ℕ} {b : Box} {rs : List Root} (hc : check n b rs = true)
    {x : Pt} (hx : inside b x) : ∃ r ∈ rs, hull r x := by
  induction n generalizing x b rs with
  | zero =>
    rw [check] at hc
    exact (inhabited_box hx (of_decide_eq_true hc)).elim
  | succ n ih =>
    rw [check] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨ho, hn⟩, hfaces⟩ := hc.resolve_left (inhabited_box hx)
    simp at hn
    by_cases he : x = real (origin b)
    · obtain ⟨r,hr',hro⟩ := hn
      exact ⟨r,hr',he.symm ▸ vertex hro⟩
    · obtain ⟨p, y, t, hp, hy, ht, ht', he'⟩ := extend_ray ho hx he
      obtain ⟨r, hr, h⟩ := ih (hfaces p hp) hy
      obtain ⟨hr', hro⟩ := List.mem_filter.mp hr
      exact ⟨r,hr',on_segment (vertex hro) h ht ht' he'⟩

def expand (x : Fin 4 → ℝ) : Pt := Fin.snoc (α := fun _ => ℝ)
  (fun i => x i * (S65 : ℝ)) ((S65 : ℝ) - (∑ i, x i) * (S65 : ℝ))

lemma upper (lo hi : ℕ) (i : Fin 4) :
    ((initial lo hi).hi i.castSucc : ℝ) = tau65 i * (S65 : ℝ) := by
  fin_cases i <;> norm_num [initial, tau65, S65]

lemma start {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi ≤ S65) {x : Fin 4 → ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ tau65 i)
    (ha : (lo : ℝ) / S65 ≤ ∑ i, x i) (hb : (∑ i, x i) ≤ (hi : ℝ) / S65) :
    inside (initial lo hi) (expand x) := by
  have hs : (0 : ℝ) < S65 := by norm_num [S65]
  constructor
  · rw [Fin.sum_univ_castSucc]
    simp only [expand, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.sum_mul]
    ring
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [expand, Fin.snoc_last]
      change (((S65 - hi : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((S65 - lo : ℕ) : ℝ))
      rw [Nat.cast_sub hhi, Nat.cast_sub (hlo.trans hhi)]
      exact ⟨sub_le_sub_left ((le_div_iff₀ hs).mp hb) _,
        sub_le_sub_left ((div_le_iff₀ hs).mp ha) _⟩
    · have hzero : (initial lo hi).lo j.castSucc = 0 := by fin_cases j <;> rfl
      rw [hzero, Nat.cast_zero, upper]
      simp only [expand, Fin.snoc_castSucc]
      exact ⟨mul_nonneg (hx j).1 hs.le, mul_le_mul_of_nonneg_right (hx j).2 hs.le⟩

end Cover

theorem cover_sound (lo hi : ℕ) (roots : List (Fin 5 → Fin 4 → ℕ))
    (hc : coverCheck lo hi roots = true) : covers65 lo hi roots := by
  simp only [coverCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  intro x hx ha hb
  have hi' := start hc.1.1 hc.1.2 hx ha hb
  obtain ⟨r, hr, t, ht, ht', he⟩ := check_sound hc.2 hi'
  refine ⟨r, hr, t, ht, ht', ?_⟩
  intro j
  have hj := he j
  simp only [expand, Fin.snoc_castSucc] at hj
  have hs : (S65 : ℝ) ≠ 0 := by norm_num [S65]
  calc
    x j = (∑ i, t i * (r i j : ℝ)) / (S65 : ℝ) := (eq_div_iff hs).mpr hj
    _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]

end
end OrdinalMaxCut.Blocks

set_option autoImplicit false
namespace OrdinalMaxCut.Blocks

private theorem sumFour_eq (u : Fin 4 → ℤ) : sumFour u = ∑ i, u i := by
  rw [Fin.sum_univ_four]
  rfl

noncomputable def atPt (f : Band) (x : GridPt) : Vertex65 :=
  (fun i => (mb x i : ℝ) / S65, fun j => (mq f x j : ℝ) / scaleQ f)

noncomputable def affineQ (f : Band) (α : ℝ) (j : Fin 7) : ℝ :=
  (((f.hi : ℝ) - S65 * α) * f.l j + (S65 * α - f.lo) * f.u j) / scaleQ f

theorem mq_pos (f : Band) (hf : f.lo < f.hi) : 0 < scaleQ f :=
  Nat.mul_pos (by decide) (Nat.sub_pos_of_lt hf)

theorem tier_correct (s : Fin 4) : (tier s : ℝ) = (S65 : ℝ) * tau65 s := by
  fin_cases s <;> norm_num [tier, S65, tau65, Fin.ext_iff, Fin.coe_ofNat_eq_mod]

end OrdinalMaxCut.Blocks

/-! Exact conic reconstruction on the eight blocks and the pivot. -/
set_option autoImplicit false
namespace OrdinalMaxCut.Blocks
private lemma num_inj : Function.Injective num65 := by
  intro i j
  rcases i with _|⟨b,k⟩ <;> rcases j with _|⟨c,l⟩ <;>
    simp [num65] <;> split_ifs <;> simp_all <;> omega

private lemma pos_inj (a b i j : Node65) :
    pos65 a b = pos65 i j ↔ a = i ∧ b = j := by
  have hn (x : Node65) : num65 x ≤ 8 := by
    rcases x with _|⟨s,k⟩
    · decide
    · cases s <;> simp [num65] <;> omega
  constructor
  · intro h
    have hh := congrArg Fin.val h
    simp only [pos65] at hh
    have hb := hn b
    have hj := hn j
    exact ⟨num_inj (by omega), num_inj (by omega)⟩
  · rintro ⟨rfl,rfl⟩; rfl

noncomputable def edge65D (D : Block → Block → ℝ) (r : Block → ℝ) : Node65 → Node65 → ℝ
  | none, none => 0
  | some i, none | none, some i => r i
  | some i, some j => D i j

noncomputable def dot65 (E : Node65 → Node65 → ℝ) (c : Coef) : ℝ :=
  ∑ i, ∑ j, (c i j : ℝ) * E i j

private lemma read_add (a : Vec) (i j x y : Node65) (v : ℤ) :
    read65 (add65 a i j v) x y =
      read65 a x y + if i = x then (if j = y then v else 0) else 0 := by
  unfold read65 add65
  simp only [Vector.getElem_set, ← Fin.ext_iff, pos_inj]
  by_cases hi : i = x <;> by_cases hj : j = y <;> simp_all [read65]

private lemma dot_add (E : Node65 → Node65 → ℝ) (a : Vec) (i j : Node65) (v : ℤ) :
    dot65 E (read65 (add65 a i j v)) = dot65 E (read65 a) + (v : ℝ)*E i j := by
  simp only [dot65, read_add, Int.cast_add, Int.cast_ite, Int.cast_zero,
    add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Fintype.sum_ite_eq]

variable {D : Block → Block → ℝ} {r : Block → ℝ}
private lemma edge_nn (hd : Quotient D r) (i j : Node65) : 0 ≤ edge65D D r i j := by
  cases i <;> cases j <;> simp [edge65D, hd.rn, hd.nn]

private lemma edge_symm (hd : Quotient D r) (i j : Node65) :
    edge65D D r i j = edge65D D r j i := by
  cases i <;> cases j <;> simp [edge65D, hd.sy]

private lemma edge_tri (hd : Quotient D r) (i j k : Node65) :
    edge65D D r i j ≤ edge65D D r i k + edge65D D r k j := by
  rcases i with _|i <;> rcases j with _|j <;> rcases k with _|k <;>
    simp [edge65D, hd.rn, hd.nn, hd.tri, hd.via, hd.radial]
  all_goals first | linarith [hd.rn k] | linarith [hd.radial j k, hd.sy j k]

private lemma step_mono (hd : Quotient D r) (a : Vec) (w : Gen65 × ℕ) :
    dot65 (edge65D D r) (read65 a) ≤ dot65 (edge65D D r) (read65 (step65 a w)) := by
  rcases w with ⟨g,n⟩
  cases g with
  | tri i j k =>
    simp only [step65, dot_add, Int.cast_neg, Int.cast_natCast]
    linarith only [mul_le_mul_of_nonneg_left (edge_tri hd i j k) (Nat.cast_nonneg (α := ℝ) n)]
  | ord i j =>
    by_cases hs : i.2 < j.2
    · simp only [step65, if_pos hs, dot_add, Int.cast_neg, Int.cast_natCast, edge65D]
      linarith only [mul_le_mul_of_nonneg_left (hd.ordered i j hs) (Nat.cast_nonneg (α := ℝ) n)]
    · simp [step65, hs]

private lemma vec_nn (hd : Quotient D r) (ws : List (Gen65 × ℕ)) :
    0 ≤ dot65 (edge65D D r) (read65 (buildVec ws)) := by
  have aux (a : Vec) (l : List (Gen65 × ℕ)) :
      dot65 (edge65D D r) (read65 a) ≤ dot65 (edge65D D r) (read65 (l.foldl step65 a)) := by
    induction l generalizing a with
    | nil => exact le_rfl
    | cons x xs ih => exact (step_mono hd a x).trans (ih _)
  exact le_trans (by simp [dot65,read65]) (aux (Vector.replicate 81 0) ws)

theorem cone_sound (hd : Quotient D r) (c : Coef) (hs : ∀ i j, c i j = c j i)
    (scale den : ℕ) (ws : List (Gen65 × ℕ)) (hc : coneCheck c scale den ws = true) :
    0 ≤ dot65 (edge65D D r) c := by
  let v := buildVec ws
  have members (i : Node65) : i ∈ ns65 := by
    rcases i with _ | ⟨b,k⟩
    · decide
    · cases b <;> fin_cases k <;> decide
  simp only [coneCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  have hp := hc.1
  have h (i j : Node65) := hc.2 i (members i) j (members j)
  let E := edge65D D r
  have hp' : (0 : ℝ) < 2 * den := by positivity
  have h₁ (i j : Node65) : (read65 v i j + read65 v j i) * (scale : ℤ) ≤
      2 * (den : ℤ) * c i j := by
    rcases le_total (num65 i) (num65 j) with he|he
    · exact h i j he
    · rw [add_comm, hs i j]; exact h j i he
  have h₂ (i j : Node65) :
      ((read65 v i j : ℝ) * E i j + (read65 v j i : ℝ) * E j i) * scale ≤
        2 * den * ((c i j : ℝ) * E i j) := by
    have h₃ := (Int.cast_le (R := ℝ)).mpr (h₁ i j)
    push_cast at h₃
    have h₄ : E j i = E i j := edge_symm hd j i
    rw [h₄]
    have h₅ : 0 ≤ E i j := edge_nn hd i j
    linarith only [mul_le_mul_of_nonneg_right h₃ h₅]
  apply nonneg_of_mul_nonneg_right _ hp'
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => h₂ i j))
  simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  rw [Finset.sum_comm (f := fun i j => (read65 v j i : ℝ) * E j i)] at hsum
  have hn : 0 ≤ dot65 E (read65 v) := vec_nn hd ws
  exact le_trans (mul_nonneg (add_nonneg hn hn) (Nat.cast_nonneg scale)) hsum

end OrdinalMaxCut.Blocks

/-! Exact scaling of the integer pair coefficients. Each prepared vertex stores
its masses, comparison coefficients and drift in three independent units. -/

set_option autoImplicit false
namespace OrdinalMaxCut.Blocks
open Finset

private theorem mass_units (f : Band) (x : GridPt) (i : Block) :
    (mb x i : ℝ) = (S65 : ℝ) * (atPt f x).1 i := by
  have hn : (S65 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  exact (mul_div_cancel₀ (mb x i : ℝ) hn).symm

private theorem prepared_b (f : Band) (e : Bool) (x : GridPt) (i : Block) :
    ((prepare f e x).b i : ℝ) = (S65 : ℝ) * (atPt f x).1 i := by
  rw [← mass_units]
  rcases i with ⟨b, s⟩
  cases b <;> simp [prepare, pack65, Vector.getElem_ofFn]

private theorem prepared_q (f : Band) (hf : f.lo < f.hi) (e : Bool) (x : GridPt) (j : Fin 7) :
    ((prepare f e x).q j : ℝ) = (scaleQ f : ℝ) * (atPt f x).2 j := by
  have hn : (scaleQ f : ℝ) ≠ 0 := (Nat.cast_pos.mpr (mq_pos f hf)).ne'
  simp only [prepare, pack65, Vector.getElem_ofFn]
  exact (mul_div_cancel₀ (mq f x j : ℝ) hn).symm

private theorem kh_units (i : Block) : (kh i : ℝ) = 40 * h i := by
  rcases i with ⟨b, s⟩
  fin_cases s <;> norm_num [kh, h, h65, Fin.coe_ofNat_eq_mod]

private theorem kk_units (i : Block) : (kk i : ℝ) = (K65 : ℝ) * k i := by
  rcases i with ⟨b, s⟩
  fin_cases s <;> norm_num [kk, k, k65, K65, Fin.coe_ofNat_eq_mod]

private theorem target_units (i j : Block) :
    (target65 i j : ℝ) = (U65 : ℝ) *
      (2 * (h i + h j - 2*h i*h j - 42/65*(if i.1 = j.1 then 0 else 1))) := by
  by_cases hij : i.1 = j.1 <;>
    simp [target65, hij, kh_units, U65] <;> ring

private theorem rad_index (e : Bool) (i : Block) : radI e i = rad (ib e : ℝ) i := by
  cases e <;> simp [radI, rad, ib]

private theorem prepared_drift (f : Band) (e : Bool) (x : GridPt) :
    ((prepare f e x).drift : ℝ) =
      (S65 : ℝ) * K65 * ((ib e : ℝ) - L (atPt f x).1 kA) := by
  have hsum : (∑ i : Fin 4, (mb x (true,i) : ℝ) * (kk (true,i) : ℝ)) =
      (S65 : ℝ) * K65 * L (atPt f x).1 kA := by
    simp [L, kA, A, Fintype.sum_prod_type, Fintype.sum_bool, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mass_units f, kk_units]
    ring
  simp only [prepare, pack65, Vector.getElem_ofFn, sumFour_eq, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum, hsum]
  ring

private theorem edge_pair_units (f : Band) (hf : f.lo < f.hi) (e : Bool)
    (a b c d : GridPt) (i j : Block) :
    (intPair f e (prepare f e a) (prepare f e b) (prepare f e c) (prepare f e d)
      (some i) (some j) : ℝ) =
    (huge f : ℝ) * (X i j (atPt f a) (atPt f b) *
      Y (ib e : ℝ) i j (atPt f c) (atPt f d)) := by
  have hu : (scaleQ f : ℝ) = (U65 : ℝ) * ((f.hi - f.lo : ℕ) : ℝ) := Nat.cast_mul _ _
  simp only [intPair, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_natCast,
    prepared_b, prepared_q f hf, prepared_drift, kk_units, target_units, X, Y,
    huge, Nat.cast_mul, Nat.cast_pow, hu]
  ring

private theorem radius_pair_units (f : Band) (hf : f.lo < f.hi) (e : Bool)
    (a b c d : GridPt) (i : Block) :
    let g := intPair f e (prepare f e a) (prepare f e b) (prepare f e c) (prepare f e d)
    (g (some i) none : ℝ) + (g none (some i) : ℝ) =
      (huge f : ℝ) * (4 * ((atPt f a).1 i * (atPt f b).2 (rad (ib e : ℝ) i) +
                           (atPt f b).1 i * (atPt f a).2 (rad (ib e : ℝ) i))) := by
  simp only [intPair, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_natCast,
    Int.cast_ofNat, prepared_b, prepared_q f hf, rad_index, huge, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem dot_parts (D : Block → Block → ℝ) (r : Block → ℝ) (g : Coef) :
    dot65 (edge65D D r) g =
      (∑ i, ∑ j, (g (some i) (some j) : ℝ) * D i j) +
        ∑ i, ((g (some i) none : ℝ) + (g none (some i) : ℝ)) * r i := by
  simp only [dot65, Fintype.sum_option, edge65D, add_mul, mul_zero, zero_add, sum_add_distrib]
  ac_rfl

/-- Scaling the real pair form by the positive common integer unit yields
precisely the dot product used by the conic checker. -/
theorem intPair_sound (f : Band) (hf : f.lo < f.hi) (e : Bool)
    (D : Block → Block → ℝ) (r : Block → ℝ) (a b c d : GridPt) :
    dot65 (edge65D D r)
      (intPair f e (prepare f e a) (prepare f e b) (prepare f e c) (prepare f e d)) =
    (huge f : ℝ) * pairForm (ib e : ℝ) D r (atPt f a) (atPt f b) (atPt f c) (atPt f d) := by
  rw [dot_parts, pairForm, mul_add, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [edge_pair_units f hf]
    ring
  · refine sum_congr rfl fun i _ => ?_
    rw [radius_pair_units f hf]
    ring

end OrdinalMaxCut.Blocks

set_option autoImplicit false
namespace OrdinalMaxCut.Blocks

private theorem sym_pair (f : Band) (e : Bool) (a b c d : FastPt) (u v : Node65) :
    intPair f e a b c d u v = intPair f e a b c d v u := by
  rcases u with _|i <;> rcases v with _|j <;> try rfl
  have ht : tag i j = tag j i := by
    unfold tag
    by_cases hij : i.1 = j.1
    · simp [hij]
    · simp [hij, Ne.symm hij]
  have hc : target65 i j = target65 j i := by
    unfold target65
    by_cases hh : i.1 = j.1 <;> simp [hh, Ne.symm] <;> ring
  simp only [intPair, ht, hc]
  rw [add_comm (kk i * _) (kk j * _)]
  congr 1
  ring

theorem sym_six (f : Band) (e : Bool) (a b c d : FastPt) (i j : Node65) :
    six65 f e a b c d i j = six65 f e a b c d j i := by
  simp only [six65, sym_pair f e _ _ _ _ i j]

theorem test_sound (f : Band) (hf : f.lo < f.hi) (e : Bool) (a b c d : GridPt)
    (den : ℕ) (terms : List (Gen65 × ℕ)) (h : test65 f e a b c d den terms = true)
    (D : Block → Block → ℝ) (r : Block → ℝ) (hd : Quotient D r) :
    0 ≤ polar65 (if e then 1 else 0) D r (atPt f a) (atPt f b) (atPt f c) (atPt f d) := by
  have aux (a b c d : GridPt) :
      dot65 (edge65D D r) (intPair f e (prepare f e a) (prepare f e b) (prepare f e c)
        (prepare f e d)) =
      (huge f : ℝ) * pairForm (if e then 1 else 0) D r
        (atPt f a) (atPt f b) (atPt f c) (atPt f d) := by
    simpa only [ib, Int.cast_ite, Int.cast_one, Int.cast_zero] using intPair_sound f hf e D r a b c d
  let p := prepare f e
  have cc := cone_sound hd _ (sym_six f e (p a) (p b) (p c) (p d))
    (48 * huge f) (den * 2^48) terms h
  have hp : 0 < (huge f : ℝ) := by
    have hq := mq_pos f hf
    unfold huge S65 K65
    positivity
  apply nonneg_of_mul_nonneg_right _ hp
  simp only [polar65, mul_add, ← aux]
  simpa only [dot65, six65, Int.cast_add, add_mul, Finset.sum_add_distrib] using cc

end OrdinalMaxCut.Blocks

/-! Assemble the simplex inequalities into the comparison throughout a slab. -/
set_option autoImplicit false
noncomputable section
namespace OrdinalMaxCut.Blocks

def Good65 (f : Band) : Prop :=
  ∀ α : ℝ, (f.lo : ℝ) / S65 ≤ α → α ≤ (f.hi : ℝ) / S65 →
    ∀ (e : ℝ) (b : Block → ℝ) (D : Block → Block → ℝ) (r : Block → ℝ),
      (e = 0 ∨ e = 1) → (∀ i, 0 ≤ b i) →
      (∀ s, b (true,s) + b (false,s) = tau65 s) → L b A = α →
      Quotient D r → 0 ≤ comparison 1 (affineQ f α) e b D r

/-- Use the cover to locate the four masses on side A in one root simplex. -/
theorem glue65 (f : Band) (roots : List (Fin 5 → GridPt)) (hc : covers65 f.lo f.hi roots)
    (hp : ∀ (root : Fin 5 → GridPt), root ∈ roots → ∀ (e : ℝ), (e = 0 ∨ e = 1) →
      ∀ (D : Block → Block → ℝ) (r : Block → ℝ), Quotient D r → ∀ (x : Fin 4 → ℝ),
      (∃ t : Fin 5 → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
        ∀ j, x j = ∑ i, t i * ((root i j : ℝ) / S65)) →
      0 ≤ comparison 1 (affineQ f (∑ i, x i)) e
        (fun i => if i.1 then x i.2 else tau65 i.2 - x i.2) D r) : Good65 f := by
  intro α hlo hhi e b D r he hn hw hm hd
  let x := fun s => b (true,s)
  have hx (s : Fin 4) : 0 ≤ x s ∧ x s ≤ tau65 s :=
    ⟨hn _, by unfold x; linarith [hw s, hn (false,s)]⟩
  have ht : (∑ i, x i) = α := by
    simpa [x, L, A, Fintype.sum_prod_type, Fintype.sum_bool] using hm
  have hb : (fun i : Block => if i.1 then x i.2 else tau65 i.2 - x i.2) = b := by
    funext i
    rcases i with ⟨c,s⟩
    cases c
    · change tau65 s - b (true,s) = b (false,s)
      linarith [hw s]
    · rfl
  obtain ⟨root, hr, h⟩ := hc x hx (by rw [ht]; exact hlo) (by rw [ht]; exact hhi)
  have h' := hp root hr e he D r hd x h
  rw [ht, hb] at h'
  exact h'

private lemma bary_mass (f : Band) (root : Fin 5 → GridPt) (x : Fin 4 → ℝ)
    (t : Fin 5 → ℝ) (ht : ∑ i, t i = 1)
    (hx : ∀ j, x j = ∑ i, t i * ((root i j : ℝ) / S65)) :
    (fun s => ∑ i, t i * (atPt f (root i)).1 s) =
      (fun i : Block => if i.1 then x i.2 else tau65 i.2 - x i.2) := by
  funext s
  rcases s with ⟨a,j⟩
  cases a
  · have htier (i : Fin 5) : (atPt f (root i)).1 (false,j) =
        tau65 j - (root i j : ℝ) / S65 := by
      simp only [atPt, mb, Bool.false_eq_true, if_false, Int.cast_sub, tier_correct,
        Int.cast_natCast, sub_div]
      rw [mul_comm, mul_div_cancel_right₀ _ (by norm_num [S65])]
    change (∑ i, t i * (atPt f (root i)).1 (false,j)) = tau65 j - x j
    simp only [htier, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ht, one_mul, hx]
  · simpa [atPt, mb] using (hx j).symm

private lemma bary_sum (root : Fin 5 → GridPt) (x : Fin 4 → ℝ) (t : Fin 5 → ℝ)
    (hx : ∀ j, x j = ∑ i, t i * ((root i j : ℝ) / S65)) :
    (∑ i, t i * ∑ j, (root i j : ℝ)) = S65 * ∑ j, x j := by
  simp only [hx, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, mul_div_cancel₀ _ (by norm_num [S65])]

private lemma bary_linear (a t : Fin 5 → ℝ) (ht : ∑ i, t i = 1)
    (l h u v c : ℝ) :
    (∑ i, t i * (((h - a i) * u + (a i - l) * v) / c)) =
    ((h - ∑ i, t i * a i) * u + ((∑ i, t i * a i) - l) * v) / c := by
  have term (i : Fin 5) :
      t i * (((h - a i) * u + (a i - l) * v) / c) =
      (((t i * h - t i * a i) * u + (t i * a i - t i * l) * v) * c⁻¹) := by
    rw [div_eq_mul_inv]
    ring
  simp_rw [term]
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ht, one_mul, div_eq_mul_inv]

private lemma bary_coeff (f : Band) (root : Fin 5 → GridPt) (x : Fin 4 → ℝ)
    (t : Fin 5 → ℝ) (ht : ∑ i, t i = 1)
    (hx : ∀ j, x j = ∑ i, t i * ((root i j : ℝ) / S65)) :
    (fun j => ∑ i, t i * (atPt f (root i)).2 j) = affineQ f (∑ i, x i) := by
  funext j
  simp only [atPt, mq, sumFour_eq, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_sum]
  rw [bary_linear _ _ ht, bary_sum root x t hx]
  rfl

/-- Both the eight masses and seven coefficients are affine in the same
simplex coordinates. Apply the quartic polarization bound with those weights. -/
theorem leaf65 (f : Band) (root : Fin 5 → GridPt) (e : ℝ) (he : e = 0 ∨ e = 1)
    (D : Block → Block → ℝ) (r : Block → ℝ) (hd : Quotient D r) (x : Fin 4 → ℝ)
    (hx : ∃ t : Fin 5 → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
      ∀ j, x j = ∑ i, t i * ((root i j : ℝ) / S65))
    (hpol : ∀ i j k l : Fin 5, i ≤ j → j ≤ k → k ≤ l →
      0 ≤ polar65 e D r (atPt f (root i)) (atPt f (root j))
        (atPt f (root k)) (atPt f (root l))) :
    0 ≤ comparison 1 (affineQ f (∑ i, x i)) e
      (fun i => if i.1 then x i.2 else tau65 i.2 - x i.2) D r := by
  obtain ⟨t,ht,ht',hx'⟩ := hx
  have hp := polar_sound e D r he hd.sy (fun i => atPt f (root i)) t ht ht' hpol
  rw [bary_coeff f root x t ht' hx', bary_mass f root x t ht' hx'] at hp
  exact hp

end OrdinalMaxCut.Blocks
end

/-!
# Soundness of the binary midpoint subdivision

A split replaces one of two vertices with their midpoint. Its two children
cover the whole parent simplex, including shared faces and degenerate cases.
The test on a leaf can be any Boolean predicate on an offset and the five vertex IDs.
-/

set_option autoImplicit false
namespace OrdinalMaxCut.Blocks

inductive Tree65 where
  | leaf (off : ℕ)
  | split (i j : Fin 5) (mid : ℕ) (left right : Tree65)

def treeCheck (pts : ℕ → Fin 4 → ℕ) (leafOK : ℕ → (Fin 5 → ℕ) → Bool)
    (v : Fin 5 → ℕ) (tr : Tree65) : Bool :=
  match tr with
  | .leaf off => leafOK off v
  | .split i j mid left right =>
    decide (i ≠ j) &&
    decide (∀ c, 2 * pts mid c = pts (v i) c + pts (v j) c) &&
    treeCheck pts leafOK (Function.update v i mid) left &&
    treeCheck pts leafOK (Function.update v j mid) right

def inside65 (pts : ℕ → Fin 4 → ℕ) (v : Fin 5 → ℕ) (x : Fin 4 → ℝ) : Prop :=
  ∃ t : Fin 5 → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
    ∀ j, x j = ∑ i, t i * ((pts (v i) j : ℝ) / (523449139200 : ℝ))

/-- Move equal portions of the two endpoint weights to their midpoint.
The endpoint with the smaller coefficient is removed from the simplex. -/
private lemma inside65_child (pts : ℕ → Fin 4 → ℕ) (v : Fin 5 → ℕ)
    (x : Fin 4 → ℝ) (i j : Fin 5) (mid : ℕ)
    (hne : i ≠ j) (hm : ∀ c, 2 * pts mid c = pts (v i) c + pts (v j) c)
    (t : Fin 5 → ℝ) (hn : ∀ k, 0 ≤ t k) (ht : ∑ k, t k = 1)
    (hx : ∀ c, x c = ∑ k, t k * ((pts (v k) c : ℝ) / (523449139200 : ℝ)))
    (hle : t i ≤ t j) : inside65 pts (Function.update v i mid) x := by
  let w (k : Fin 5) := t k + (if k = i then t i else 0) - (if k = j then t i else 0)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro k
    by_cases he : k = j
    · subst k
      simpa [w, hne.symm] using sub_nonneg.mpr hle
    · simp only [w, if_neg he, sub_zero]
      exact add_nonneg (hn k) (by split <;> simp [hn])
  · simp [w, Finset.sum_sub_distrib, Finset.sum_add_distrib, ht]
  · intro c
    have hmid : 2 * (pts mid c : ℝ) = (pts (v i) c : ℝ) + (pts (v j) c : ℝ) := by
      exact_mod_cast hm c
    let a := t i * ((pts (v j) c : ℝ) / (523449139200 : ℝ))
    have eq (k : Fin 5) :
        w k * ((pts (Function.update v i mid k) c : ℝ) / (523449139200 : ℝ)) =
          t k * ((pts (v k) c : ℝ) / (523449139200 : ℝ)) +
            (if k = i then a else 0) - (if k = j then a else 0) := by
      by_cases hi : k = i
      · subst k
        simp [w, a, hne]
        linarith only [congrArg (fun z : ℝ => t i * z) hmid]
      · simp only [w, Function.update_of_ne hi, if_neg hi, add_zero]
        by_cases hj : k = j
        · subst k
          simp [a, sub_mul]
        · simp only [if_neg hj, sub_zero]
    simp only [eq, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp [hx]

theorem tree_sound (pts : ℕ → Fin 4 → ℕ) (leafOK : ℕ → (Fin 5 → ℕ) → Bool)
    (v : Fin 5 → ℕ) (tr : Tree65) (x : Fin 4 → ℝ)
    (hc : treeCheck pts leafOK v tr = true) (hx : inside65 pts v x) :
    ∃ off v', leafOK off v' = true ∧ inside65 pts v' x := by
  induction tr generalizing v with
  | leaf off => exact ⟨off, v, hc, hx⟩
  | split i j mid left right ihl ihr =>
    simp only [treeCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hne, hm⟩, hl⟩, hr⟩ := hc
    obtain ⟨t, hn, ht, hcoord⟩ := hx
    rcases le_total (t i) (t j) with h | h
    · exact ihl _ hl (inside65_child pts v x i j mid hne hm t hn ht hcoord h)
    · have hm' (c) : 2 * pts mid c = pts (v j) c + pts (v i) c :=
        (hm c).trans (Nat.add_comm _ _)
      exact ihr _ hr (inside65_child pts v x j i mid hne.symm hm' t hn ht hcoord h)

end OrdinalMaxCut.Blocks

/-!
# Verifying all 70 control references on a simplicial leaf

The table stores a control once per side and multiset of vertex IDs.
A leaf checks its references in lexicographic order of slot quadruples.
Adjacent exchanges reorder the four IDs for comparison with a table key.
-/

set_option autoImplicit false
namespace OrdinalMaxCut.Blocks

abbrev Key65 := ℕ × ℕ × ℕ × ℕ

private def sort12 (x : Key65) : Key65 :=
  if x.1 ≤ x.2.1 then x else (x.2.1, x.1, x.2.2)

private def sort23 (x : Key65) : Key65 :=
  if x.2.1 ≤ x.2.2.1 then x else (x.1, x.2.2.1, x.2.1, x.2.2.2)

private def sort34 (x : Key65) : Key65 :=
  if x.2.2.1 ≤ x.2.2.2 then x else (x.1, x.2.1, x.2.2.2, x.2.2.1)

def sortedTuple (a b c d : ℕ) : Key65 :=
  sort12 (sort23 (sort12 (sort34 (sort23 (sort12 (a,b,c,d))))))

private theorem sorted_polar (e : ℝ) (D : Block → Block → ℝ) (r : Block → ℝ)
    (pt : ℕ → Vertex65) (a b c d : ℕ) :
    let x := sortedTuple a b c d
    polar65 e D r (pt x.1) (pt x.2.1) (pt x.2.2.1) (pt x.2.2.2) =
      polar65 e D r (pt a) (pt b) (pt c) (pt d) := by
  let F (x : Key65) := polar65 e D r (pt x.1) (pt x.2.1) (pt x.2.2.1) (pt x.2.2.2)
  have h12 (x) : F (sort12 x) = F x := by
    unfold sort12
    split
    · rfl
    · exact (swap_first e D r _ _ _ _).symm
  have h23 (x) : F (sort23 x) = F x := by
    unfold sort23
    split
    · rfl
    · exact (swap_middle e D r _ _ _ _).symm
  have h34 (x) : F (sort34 x) = F x := by
    unfold sort34
    split
    · rfl
    · exact (swap_last e D r _ _ _ _).symm
  change F (sortedTuple a b c d) = F (a,b,c,d)
  simp only [sortedTuple, h12, h23, h34]

private abbrev Quad65 := Fin 5 × Fin 5 × Fin 5 × Fin 5

private def positions : List (Fin 5) := [0,1,2,3,4]

private def after65 (i : Fin 5) : List (Fin 5) :=
  positions.filter fun j => decide (i ≤ j)

private def quadruples : List Quad65 :=
  positions.flatMap fun i =>
    (after65 i).flatMap fun j =>
      (after65 j).flatMap fun k =>
        (after65 k).map fun l => (i,j,k,l)

theorem control_count65 : quadruples.length = 70 := by decide

private theorem quadruples_complete (i j k l : Fin 5)
    (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) : (i,j,k,l) ∈ quadruples := by
  have all (s : Fin 5) : s ∈ positions := by fin_cases s <;> decide
  have tail {a b : Fin 5} (h : a ≤ b) : b ∈ after65 a :=
    List.mem_filter.mpr ⟨all b, decide_eq_true h⟩
  exact List.mem_flatMap.mpr ⟨i, all i,
    List.mem_flatMap.mpr ⟨j, tail hij,
      List.mem_flatMap.mpr ⟨k, tail hjk,
        List.mem_map.mpr ⟨l, tail hkl, rfl⟩⟩⟩⟩

private def slotKey65 (v : Fin 5 → ℕ) (q : Quad65) : Key65 :=
  sortedTuple (v q.1) (v q.2.1) (v q.2.2.1) (v q.2.2.2)

private def scan65 (e : Bool) (key : ℕ → Bool × Key65) (n : ℕ)
    (ref : ℕ → ℕ) (v : Fin 5 → ℕ) (off : ℕ) : List Quad65 → Bool
  | [] => true
  | q :: qs =>
    let t := ref off
    decide (t < n) && decide (key t = (e, slotKey65 v q)) &&
      scan65 e key n ref v (off + 1) qs

def leafCheck (e : Bool) (key : ℕ → Bool × Key65) (n : ℕ) (ref : ℕ → ℕ)
    (off : ℕ) (v : Fin 5 → ℕ) : Bool :=
  scan65 e key n ref v off quadruples

private theorem scan65_sound (e : Bool) (key : ℕ → Bool × Key65) (n : ℕ)
    (ref : ℕ → ℕ) (v : Fin 5 → ℕ) (off : ℕ) (qs : List Quad65)
    (hc : scan65 e key n ref v off qs = true) (q : Quad65) (hq : q ∈ qs) :
    ∃ t, t < n ∧ key t = (e, slotKey65 v q) := by
  induction qs generalizing off with
  | nil => simp at hq
  | cons a rest ih =>
    simp only [scan65, Bool.and_eq_true, decide_eq_true_eq] at hc
    rcases List.mem_cons.mp hq with he | hq
    · subst q
      exact ⟨ref off, hc.1⟩
    · exact ih _ hc.2 hq

theorem leaf_sound (e : Bool) (key : ℕ → Bool × Key65) (n : ℕ)
    (ref : ℕ → ℕ) (off : ℕ) (v : Fin 5 → ℕ)
    (pt : ℕ → Vertex65) (D : Block → Block → ℝ) (r : Block → ℝ)
    (h : ∀ t, t < n → 0 ≤ polar65 (if (key t).1 then 1 else 0) D r
      (pt (key t).2.1) (pt (key t).2.2.1) (pt (key t).2.2.2.1) (pt (key t).2.2.2.2))
    (hc : leafCheck e key n ref off v = true) :
    ∀ i j k l : Fin 5, i ≤ j → j ≤ k → k ≤ l →
      0 ≤ polar65 (if e then 1 else 0) D r (pt (v i)) (pt (v j)) (pt (v k)) (pt (v l)) := by
  intro i j k l hij hjk hkl
  obtain ⟨t, ht, he⟩ := scan65_sound e key n ref v off quadruples hc _
    (quadruples_complete i j k l hij hjk hkl)
  have hv := h t ht
  rw [he] at hv
  rw [← sorted_polar (if e then 1 else 0) D r pt (v i) (v j) (v k) (v l)]
  exact hv

end OrdinalMaxCut.Blocks

/-! The mesh checker verifies an initial simplex cover of a band and both
midpoint subdivision trees associated to each root. -/
set_option autoImplicit false
namespace OrdinalMaxCut.Blocks

structure Root65 where
  ids : Fin 5 → ℕ
  first : Tree65
  second : Tree65

def mesh65 (f : Band) (pt : ℕ → GridPt) (key : ℕ → Bool × Key65) (n : ℕ)
    (ref : ℕ → ℕ) (roots : List Root65) : Bool :=
  coverCheck f.lo f.hi (roots.map (fun R i => pt (R.ids i))) &&
    roots.all (fun R => treeCheck pt (leafCheck true key n ref) R.ids R.first &&
      treeCheck pt (leafCheck false key n ref) R.ids R.second)

private lemma inside_mesh (pt : ℕ → GridPt) (ids : Fin 5 → ℕ) (x : Fin 4 → ℝ) :
    inside65 pt ids x ↔
      ∃ t : Fin 5 → ℝ, (∀ i, 0 ≤ t i) ∧ (∑ i, t i) = 1 ∧
        ∀ j, x j = ∑ i, t i * ((pt (ids i) j : ℝ) / S65) := by
  unfold inside65
  rw [show (S65 : ℝ) = 523449139200 by norm_num [S65]]

/-- A checked mesh reduces validity across the band to nonnegativity
of its indexed list of polar controls. -/
theorem mesh_sound (f : Band) (pt : ℕ → GridPt) (key : ℕ → Bool × Key65) (n : ℕ)
    (ref : ℕ → ℕ) (roots : List Root65) (hc : mesh65 f pt key n ref roots = true)
    (h : ∀ (D : Block → Block → ℝ) (r : Block → ℝ), Quotient D r →
      ∀ t, t < n → 0 ≤ polar65 (if (key t).1 then 1 else 0) D r
        (atPt f (pt (key t).2.1)) (atPt f (pt (key t).2.2.1))
        (atPt f (pt (key t).2.2.2.1)) (atPt f (pt (key t).2.2.2.2))) : Good65 f := by
  simp only [mesh65, Bool.and_eq_true, List.all_eq_true] at hc
  apply glue65 f _ (cover_sound _ _ _ hc.1)
  intro root hr e he D r hd x hx
  obtain ⟨R,hR,rfl⟩ := List.mem_map.mp hr
  have hin := (inside_mesh pt R.ids x).mpr hx
  have run (s : Bool) (tree : Tree65) (hs : e = if s then 1 else 0)
      (ht : treeCheck pt (leafCheck s key n ref) R.ids tree = true) :
      0 ≤ comparison 1 (affineQ f (∑ i, x i)) e
        (fun i => if i.1 then x i.2 else tau65 i.2 - x i.2) D r := by
    obtain ⟨off,v,hw,hv⟩ := tree_sound pt _ R.ids tree x ht hin
    apply leaf65 f (fun i => pt (v i)) e he D r hd x ((inside_mesh pt v x).mp hv)
    rw [hs]
    exact leaf_sound s key n ref off v (fun i => atPt f (pt i)) D r (h D r hd) hw
  rcases he with hz | ho
  · exact run false R.second hz (hc.2 R hR).2
  · exact run true R.first ho (hc.2 R hR).1

end OrdinalMaxCut.Blocks

set_option autoImplicit false
namespace OrdinalMaxCut.Blocks

def parseSplit (s : ByteArray) : ℕ → ℕ → Tree65 × ℕ
  | 0, off => (.leaf 0, off)
  | depth+1, off =>
    let tag := digit65 s off
    if tag = 0 then (.leaf (four65 s (off+1)), off+5)
    else
      let i : Fin 5 := ⟨(tag-1)/5%5, by omega⟩
      let j : Fin 5 := ⟨(tag-1)%5, by omega⟩
      let mid := two65 s (off+1)
      let (left,k) := parseSplit s depth (off+3)
      let (right,m) := parseSplit s depth k
      (.split i j mid left right,m)

def parseRoots (s : ByteArray) : ℕ → ℕ → List Root65
  | 0, _ => []
  | n+1, off =>
    let ids := Vector.ofFn (n := 5) fun j => two65 s (off+2*j.val)
    let (left,k) := parseSplit s 32 (off+10)
    let (right,m) := parseSplit s 32 k
    ⟨fun i => ids[i.val],left,right⟩ :: parseRoots s n m

def geometry65 (f : Band) (p : Page65) : Bool :=
  mesh65 f (readPt p) (readKey p) p.nControls (readRef p) (parseRoots p.src p.nRoots p.forest)

def accept65 (f : Band) (s : String) : Bool :=
  let p := page65 s
  decide (f.lo < f.hi) && geometry65 f p && checkAll f p

theorem accepted65 (f : Band) (s : String) (h : accept65 f s = true) : Good65 f := by
  let p := page65 s
  change (decide (f.lo < f.hi) && geometry65 f p && checkAll f p) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  apply mesh_sound f (readPt p) (readKey p) p.nControls (readRef p)
    (parseRoots p.src p.nRoots p.forest) h.1.2
  intro D r hd t ht
  have hw : checkControl f p t = true :=
    List.all_eq_true.mp h.2 t (List.mem_range.mpr ht)
  exact test_sound f h.1.1 _ _ _ _ _ (readDen p t) (readWeights p t) hw D r hd

end OrdinalMaxCut.Blocks
