import OrdinalMST.Priority.Arms.Reduction

/-! # Orders on a block with integer priority levels

Strict comparisons of levels suffice. Labels within a level may occur in
either order. A restriction to a closed subblock retains the choice rule.
-/
noncomputable section
namespace OrdinalMST.Priority.Arms.Force
open scoped Classical

abbrev Matrix (A : Type) := A → A → ℕ
abbrev Rel (A : Type) := A → A → Prop

variable {A B : Type}

def price (low : Bool) (i j : ℕ) := if low then min i j else max i j

def ReadyR (r : Matrix A) (k : ℕ) (x y : A) :=
  ∀ z, x ≠ z → r x z < r x y → r x z < k

structure Run (d tag : Matrix A) (w : A → ℕ) (low : Bool) (r : Matrix A)
    (live : Rel A := fun _ _ => True) : Prop where
  ord : Fixed r
  row {x y z} : x ≠ y → x ≠ z → d x y < d x z ∨ (d x y = d x z ∧ tag x y < tag x z) →
    r x y < r x z
  choose {a b x y} : live x y → a ≠ b → x ≠ y → r a b < r x y →
    x ≠ a → x ≠ b → y ≠ a → y ≠ b →
    ReadyR r (r a b) x y → ReadyR r (r a b) y x →
    price low (w a) (w b) ≤ price low (w x) (w y)

variable {d t r : Matrix A} {w : A → ℕ} {low : Bool} {a b u v : A}

variable {live : Rel A}

theorem Run.sym (h : Run d t w low r live) (x y) : r x y = r y x := h.ord.symm x y

theorem Run.lt (h : Run d t w low r live) {x y z} (ne : x ≠ y) (nz : x ≠ z)
    (lt : d x y < d x z) : r x y < r x z := h.row ne nz (.inl lt)

theorem Run.tie (h : Run d t w low r live) {x y z} (ne : x ≠ y) (nz : x ≠ z)
    (le : d x y ≤ d x z) (lt : t x y < t x z) : r x y < r x z :=
  h.row ne nz ((lt_or_eq_of_le le).imp_right fun e => ⟨e,lt⟩)

theorem Run.first (h : Run d t w low r live) (onUV : live u v) (ab : a ≠ b) (uv : u ≠ v)
    (diff : u ≠ a) (cross : u ≠ b)
    (win : price low (w u) (w v) < price low (w a) (w b))
    (x : ReadyR r (r a b) u v) (y : ReadyR r (r a b) v u) : r u v < r a b := by
  rcases lt_trichotomy (r u v) (r a b) with l|e|l
  · exact l
  · rcases h.ord.distinct uv ab e with e|e
    · exact (diff e.1).elim
    · exact (cross e.1).elim
  have va : v ≠ a := by
    rintro rfl
    rw [h.sym u v] at l
    exact lt_irrefl _ (y b ab l)
  have vb : v ≠ b := by
    rintro rfl
    rw [h.sym u v, h.sym a v] at l
    have p := y a ab.symm l
    rw [h.sym a v] at p
    exact lt_irrefl _ p
  exact (win.not_ge (h.choose onUV ab uv l diff cross va vb x y)).elim

/-- A downward closed set of predecessors except for edges already processed
at the time of ab. -/
theorem Run.guard (h : Run d t w low r) (ab : a ≠ b) (uv : u ≠ v)
    (C : Rel A) (start : C u v) (sym : ∀ {x y}, C x y → C y x) (omitB : ¬ C a b)
    (closed : ∀ {x y z}, C x y → x ≠ y → x ≠ z → r x z < r x y →
      r a b ≤ r x z → C x z)
    (wins : ∀ {x y}, C x y → x ≠ y → x ≠ a → x ≠ b → y ≠ a → y ≠ b →
      r a b < r x y → price low (w x) (w y) < price low (w a) (w b)) :
    r u v < r a b := by
  suffices aux : ∀ k x y, r x y = k → C x y → x ≠ y → r x y < r a b from
    aux _ _ _ rfl start uv
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x y eq mem ne
    rcases lt_trichotomy (r x y) (r a b) with t|t|t
    · exact t
    · rcases h.ord.distinct ne ab t with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (omitB mem).elim
      · exact (omitB (sym mem)).elim
    have ready {i j} (q : C i j) (nij : i ≠ j) (rk : r i j = k) :
        ReadyR r (r a b) i j := by
      intro z nz lt
      by_contra! late
      exact late.not_gt (ih _ (lt.trans_eq rk) _ _ rfl (closed q nij nz lt late) nz)
    have rx := ready mem ne eq
    have ry := ready (sym mem) ne.symm ((h.sym _ _).trans eq)
    have away {i j} (lt : r a b < r i j) (o : ReadyR r (r a b) i j) : i ≠ a ∧ i ≠ b := by
      constructor
      · rintro rfl
        exact lt_irrefl _ (o b ab lt)
      · rintro rfl
        have t' := o a ab.symm (by rw [h.sym i a]; exact lt)
        rw [h.sym i a] at t'
        exact lt_irrefl _ t'
    have hx := away t rx
    have hy := away (by rwa [h.sym y x]) ry
    exact ((wins mem ne hx.1 hx.2 hy.1 hy.2 t).not_ge
      (h.choose trivial ab ne t hx.1 hx.2 hy.1 hy.2 rx ry)).elim

def pull (r : Matrix A) (f : B → A) : Matrix B := fun x y => r (f x) (f y)

def Sealed (r : Matrix A) (f : B → A) :=
  ∀ x y z, x ≠ y → z ∉ Set.range f → r (f x) (f y) < r (f x) z

variable {f : B → A}

theorem Run.sub (h : Run d t w low r live) (inj : Function.Injective f)
    {ok : Rel B} (cl : ∀ x y z, ok x y → x ≠ y → z ∉ Set.range f → r (f x) (f y) < r (f x) z)
    (rev : ∀ {x y}, ok x y → ok y x) (active : ∀ x y, ok x y → live (f x) (f y))
    {D T : Matrix B} {W : B → ℕ} (hd : ∀ x y, d (f x) (f y) = D x y)
    (ht : ∀ x y, t (f x) (f y) = T x y) (hw : ∀ x, w (f x) = W x) :
    Run D T W low (pull r f) ok := by
  have ready {i j k} (a : ok i j) (ne : i ≠ j) (o : ReadyR (pull r f) k i j) :
      ReadyR r k (f i) (f j) := by
    intro z nz lt
    have mem : z ∈ Set.range f := by
      by_contra out
      exact lt.not_ge (cl i j z a ne out).le
    obtain ⟨z,rfl⟩ := mem
    exact o z (fun eq => nz (congrArg f eq)) lt
  refine ⟨⟨fun _ _ => h.sym _ _,?_⟩,?_,?_⟩
  · intro i j x y ne ne' eq
    rcases h.ord.distinct (inj.ne ne) (inj.ne ne') eq with t|t
    · exact .inl ⟨inj t.1,inj t.2⟩
    · exact .inr ⟨inj t.1,inj t.2⟩
  · intro x y z a b c
    exact h.row (inj.ne a) (inj.ne b) (by rw [hd,hd,ht,ht]; exact c)
  · intro a b x y q ab xy lt xa xb ya yb rx ry
    simpa only [hw] using h.choose (active _ _ q) (inj.ne ab) (inj.ne xy) lt (inj.ne xa)
      (inj.ne xb) (inj.ne ya) (inj.ne yb) (ready q xy rx) (ready (rev q) xy.symm ry)

theorem Sealed.sub (cl : Sealed r f) (inj : Function.Injective f) (h : Run d t w low r live)
    {D T : Matrix B} {W : B → ℕ} (hd : ∀ x y, d (f x) (f y) = D x y)
    (ht : ∀ x y, t (f x) (f y) = T x y) (hw : ∀ x, w (f x) = W x)
    (act : ∀ x y, live (f x) (f y)) : Run D T W low (pull r f) :=
  h.sub inj (fun x y z _ => cl x y z) (fun _ => trivial) (fun x y _ => act x y) hd ht hw

theorem Sealed.lift (cl : Sealed r f) (inj : Function.Injective f) {x y}
    (hit : Accepted (pull r f) x y) : Accepted r (f x) (f y) := by
  intro path
  have stay {z} (h : Before r (r (f x) (f y)) (f x) z) :
      ∃ i, f i = z ∧ Before (pull r f) (r (f x) (f y)) x i := by
    induction h with
    | refl => exact ⟨x,rfl,Before.refl _ _ _⟩
    | @tail a b _ edge ih =>
      obtain ⟨i,rfl,prev⟩ := ih
      by_cases hb : b ∈ Set.range f
      · obtain ⟨j,rfl⟩ := hb
        exact ⟨j,rfl,Relation.ReflTransGen.tail prev edge⟩
      have ne : i ≠ y := fun eq => hit (eq ▸ prev)
      exact (hit (Relation.ReflTransGen.tail prev ((cl i y b ne hb).trans edge))).elim
  obtain ⟨i,eq,h⟩ := stay path
  exact hit ((inj eq) ▸ h)

theorem cut (P : A → Prop) (hu : P u) (hv : ¬P v)
    (step : ∀ x y, P x → ¬P y → r u v ≤ r x y) : Accepted r u v := by
  intro path
  have stay (z) (h : Before r (r u v) u z) : P z := by
    induction h with
    | refl => exact hu
    | @tail x y _ e ih => exact of_not_not (fun n => e.not_ge (step x y ih n))
  exact hv (stay _ path)

def Works (d t : Matrix A) (w : A → ℕ) (low : Bool) (R : Rel A) :=
  ∀ r, Run d t w low r → ∀ x y, R x y → Accepted r x y

theorem Works.scale {R : Rel A} (h : Works d t w low R) {k : ℕ} (pos : 0 < k) :
    Works (fun x y => k * d x y) t w low R := by
  intro r g
  refine h r ⟨g.ord,?_,@g.choose⟩
  intro x y z ne nz lt
  apply g.row ne nz
  rcases lt with l|⟨e,l⟩
  · exact .inl (Nat.mul_lt_mul_of_pos_left l pos)
  · exact .inr ⟨congrArg (k * ·) e,l⟩

end OrdinalMST.Priority.Arms.Force
end
