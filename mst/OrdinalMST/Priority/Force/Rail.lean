import OrdinalMST.Priority.Force.Row

noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical
variable {A B C : Type} {L : ℕ} {low : Bool}

/-- At a tied crossing favor its designated copies. Order successive
expensive bridges from left to right. Reserve the largest tag for the
diametral pair that will be used in the next round. -/
def railKey (u q : A) (i j : Fin 5) (x y : A) : ℕ :=
  if x = u ∧ y = u then (if min i.val j.val = 0 ∧ max i.val j.val = 4 then 8 else max i.val j.val)
  else if x = q ∧ y = q then 5
  else if (x = u ∨ x = q) ∨ (y = u ∨ y = q) then 6 else 7

def railTag (P : Piece A (4*L)) (s : Matrix A) (k : ℕ) (q : A) : Matrix (Fin 5 × A) :=
  fun x y => if x.1 = y.1 then s x.2 y.2 + (if P.d x.2 y.2 = 3*L then k+23 else 0) else k + 14 + railKey P.origin q x.1 y.1 x.2 y.2

def railW (w : Fin 5 → A → ℕ) (x : Fin 5 × A) := w x.1 x.2

def stage (P : Piece A (4*L)) (s : Matrix A) (k : ℕ) (x y : A) :=
  P.d x y < 2*L ∨ P.d x y = 2*L ∧ s x y < k+8

/-- Facts needed from each arm, independent of its internal recursion. -/
structure Rail (P : Piece A (4*L)) (s : Matrix A) (k : ℕ) (q c : A)
    (w : Fin 5 → A → ℕ) (low : Bool) : Prop where
  pos : 0 < L
  tags : Tags s (k+14)
  copy : ∀ x, P.d x q = P.d x P.tip
  protect : ∀ x y, stage P s k x y → L ≤ P.d x P.tip ∨ P.d x y ≤ L
  prior : ∀ x, ¬stage P s k P.origin x → 3*L ≤ P.d P.origin x
  before : ∀ (r : Matrix A) (i : Fin 5), Run P.d s (w i) low r (stage P s k) →
    ∀ x, c ≠ x → stage P s k c x → ∃ z, q ≠ z ∧ P.d q z ≤ L ∧ r c x < r q z
  wins : ∀ i j : Fin 5, i.val + 1 = j.val →
    ∀ x y : Fin 5 × A, x.1.val ≤ j.val → y.1.val ≤ j.val → x ≠ y →
      x ≠ (i,q) → x ≠ (j,q) → y ≠ (i,q) → y ≠ (j,q) →
      x ≠ (j,c) → y ≠ (j,c) →
      price low (railW w x) (railW w y) < price low (w i q) (w j q)

variable {P : Piece A (4*L)} {s : Matrix A} {q c : A} {k : ℕ}
  {w : Fin 5 → A → ℕ} {r : Matrix (Fin 5 × A)} {i j : Fin 5}

variable (G : Rail P s k q c w low)
  (h : Run (fiveDist P) (railTag P s k q) (railW w) low r)
include G h

omit h in
theorem Rail.ne : P.origin ≠ q := by
  intro eq
  have p := G.copy P.origin
  rw [← eq,P.zero,P.span] at p
  have := G.pos
  omega

omit h in
theorem Rail.tagsAll : Tags (railTag P s k q) (2*k+40) where
  sym := by
    rintro ⟨a,x⟩ ⟨b,y⟩
    by_cases eq : a = b
    · subst b; simp [railTag,G.tags.sym x y,P.comm x y]
    simp only [railTag,eq,Ne.symm eq,if_false,railKey,min_comm a.val b.val,max_comm a.val b.val]
    simp only [and_comm (a := x = P.origin),and_comm (a := x = q), or_comm (a := x = P.origin ∨ x = q)]
  small := by
    rintro ⟨a,x⟩ ⟨b,y⟩
    have := G.tags.small x y
    simp only [railTag,railKey]
    split_ifs <;> omega

omit h in
theorem Rail.front (lt : w 4 P.origin < w 0 P.origin) :
    Front (five P) (five P).tip (railTag P s k q) (railW w) where
  far := (five P).endRadius
  cheap := lt
  last := by
    rintro ⟨i,x⟩ ne far
    have di : i ≠ 4 := by
      rintro rfl
      rw [(five P).endRadius] at far
      change 12 * L = fiveDist P (4,P.origin) (4,x) at far
      simp [fiveDist] at far
      have := P.bound P.origin x
      have := G.pos
      omega
    have nx : i ≠ 0 ∨ x ≠ P.origin := by
      by_contra! m
      exact ne (Prod.ext m.1 m.2)
    have h8 : railTag P s k q (4,P.origin) (0,P.origin) = k + 14 + 8 := by
      simp [railTag,railKey]
    change railTag P s k q (4,P.origin) (i,x) < railTag P s k q (4,P.origin) (0,P.origin)
    rw [h8]
    have := G.tags.small P.origin x
    simp only [railTag,railKey,Ne.symm di,if_false,show (4:Fin 5).val = 4 from rfl]
    by_cases hx : x = P.origin
    · have hi : i.val ≠ 0 := fun e => (nx.resolve_right (not_not.mpr hx)) (Fin.ext e)
      simp only [hx, and_self, if_true]
      split_ifs <;> omega
    · simp [hx,G.ne]

theorem Rail.earlierInside (a : Fin 5) {x y} (ne : x ≠ y) (e : stage P s k x y)
    {b : Fin 5} (ab : a ≠ b) (z : A) :
    r (a,x) (a,y) < r (a,x) (b,z) := by
  apply h.tie (by simp [ne]) (by simp [ab])
  · change fiveDist P (a,x) (a,y) ≤ _
    have d : fiveDist P (a,x) (a,y) = P.d x y := by simp [fiveDist]
    rw [d]
    rcases G.protect x y e with bound|short
    · exact le_trans (e.elim (fun h => h.le) (fun h => h.1.le)) (hidden_bridge P ab x z bound)
    · have := gap_pos L ab
      simp only [fiveDist,ab,if_false]
      omega
  · have ne3 : P.d x y ≠ 3*L := by
      have := G.pos
      unfold stage at e
      omega
    simp only [railTag,ab,ne3,if_true,if_false]
    have := G.tags.small x y
    omega

theorem Rail.arm (a : Fin 5) :
    Run P.d s (w a) low (pull r (Prod.mk a)) (stage P s k) := by
  let t := fun x y => s x y + (if P.d x y = 3*L then k+23 else 0)
  have restricted : Run P.d t (w a) low (pull r (Prod.mk a)) (stage P s k) := by
    refine h.sub (fun _ _ e => congrArg Prod.snd e) ?_ ?_ (fun _ _ _ => trivial)
      (by intros; simp [fiveDist]) (by intros; simp [railTag,t]) (fun _ => rfl)
    · rintro x y ⟨b,z⟩ e ne out
      exact G.earlierInside h a ne e (fun eq => out ⟨z,by rw [eq]⟩) _
    · intro x y e
      unfold stage; rw [P.comm y x,G.tags.sym y x]; exact e
  refine ⟨restricted.ord,?_,@restricted.choose⟩
  intro x y z a b lt
  apply restricted.row a b
  exact lt.imp_right fun e => ⟨e.1,by unfold t; rw [e.1]; exact Nat.add_lt_add_right e.2 _⟩

end OrdinalMST.Priority.Arms.Force
end
