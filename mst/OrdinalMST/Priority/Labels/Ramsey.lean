import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Finite Ramsey theorem for increasing tuples

The threshold is uniform in the ordered ground type. The recursive
step first makes the color depend only on the first point of a tuple,
then selects a single fiber of that coloring.
-/
namespace OrdinalMST.Priority.Ramsey
open scoped Classical

variable {V C : Type} [LinearOrder V] [Fintype C]

omit [LinearOrder V] in
private theorem fiber (s : Finset V) (f : V → C) (m : ℕ)
    (size : Fintype.card C * m < s.card) :
    ∃ t ⊆ s, t.card = m ∧ ∃ c, ∀ x ∈ t, f x = c := by
  classical
  have ex : ∃ c, m < (s.filter (fun x => f x = c)).card := by
    by_contra! h
    have eq : s.card = ∑ c : C, (s.filter (fun x => f x = c)).card :=
      Finset.card_eq_sum_card_fiberwise (f := f) (fun _ _ => Finset.mem_univ _)
    rw [eq] at size
    exact size.not_ge (by simpa using
      (Finset.sum_le_sum (s := Finset.univ) (fun c _ => h c)))
  obtain ⟨c,h⟩ := ex
  obtain ⟨t,sub,card⟩ := Finset.exists_subset_card_eq h.le
  exact ⟨t,sub.trans (Finset.filter_subset _ _),card,c,fun x hx => (Finset.mem_filter.mp (sub hx)).2⟩

def Uniform (s : Finset V) (f : List V → C) (k : ℕ) (c : C) : Prop :=
  ∀ l : List V, l.length = k → l.Pairwise (· < ·) → (∀ x ∈ l, x ∈ s) → f l = c

def First (s : Finset V) (f : List V → C) (k : ℕ) (g : V → C) : Prop :=
  ∀ x ∈ s, ∀ l : List V, l.length = k → l.Pairwise (· < ·) →
    (∀ y ∈ l, x < y ∧ y ∈ s) → f (x::l) = g x

omit [Fintype C] in
private theorem first_point (k : ℕ)
    (ih : ∀ m : ℕ, ∃ N : ℕ, ∀ (V : Type) [LinearOrder V] (s : Finset V),
      N ≤ s.card → ∀ f : List V → C, ∃ t ⊆ s, t.card = m ∧ ∃ c, Uniform t f k c)
    (m : ℕ) :
    ∃ N : ℕ, ∀ (V : Type) [LinearOrder V] (s : Finset V),
      N ≤ s.card → ∀ f : List V → C, ∃ t ⊆ s, t.card = m ∧ ∃ g, First t f k g := by
  classical
  induction m with
  | zero =>
    refine ⟨0,?_⟩
    intro V _ s _ f
    exact ⟨∅,Finset.empty_subset _,rfl,fun _ => f [],by simp [First]⟩
  | succ m rec =>
    obtain ⟨a,ha⟩ := rec
    obtain ⟨b,hb⟩ := ih a
    refine ⟨b+1,?_⟩
    intro V _ s size f
    let x := s.min' (Finset.card_pos.mp (by omega))
    have hx : x ∈ s := Finset.min'_mem _ _
    obtain ⟨u,us,uc,c,hc⟩ := hb V (s.erase x)
      (by rw [Finset.card_erase_of_mem hx]; omega) (fun l => f (x::l))
    obtain ⟨t,tu,tc,g,hg⟩ := ha V u uc.ge f
    have lower {y} (hy : y ∈ t) : x < y := by
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp (us (tu hy))
      exact lt_of_le_of_ne (s.min'_le y h) ne.symm
    have ne : x ∉ t := fun h => lt_irrefl x (lower h)
    refine ⟨insert x t,Finset.insert_subset hx (tu.trans (us.trans (Finset.erase_subset _ _))),
      by rw [Finset.card_insert_of_notMem ne,tc],fun y => if y = x then c else g y,?_⟩
    intro y hy l len inc mem
    rcases Finset.mem_insert.mp hy with rfl|h
    · simp only [if_true]
      exact hc l len inc fun z hz => tu ((Finset.mem_insert.mp (mem z hz).2).resolve_left
        (mem z hz).1.ne')
    · simp only [if_neg (lower h).ne']
      apply hg y h l len inc
      intro z hz
      obtain ⟨lt,hz'⟩ := mem z hz
      exact ⟨lt,(Finset.mem_insert.mp hz').resolve_left ((lower h).trans lt).ne'⟩

theorem homogeneous (C : Type) [Fintype C] (k m : ℕ) :
    ∃ N : ℕ, ∀ (V : Type) [LinearOrder V] (s : Finset V),
      N ≤ s.card → ∀ f : List V → C, ∃ t ⊆ s, t.card = m ∧ ∃ c, Uniform t f k c := by
  induction k generalizing m with
  | zero =>
    refine ⟨m,?_⟩
    intro V _ s size f
    obtain ⟨t,sub,eq⟩ := Finset.exists_subset_card_eq size
    refine ⟨t,sub,eq,f [],?_⟩
    intro l len _ _
    rw [List.length_eq_zero_iff.mp len]
  | succ k ih =>
    obtain ⟨N,hN⟩ := first_point k ih (Fintype.card C * m + 1)
    refine ⟨N,?_⟩
    intro V _ s size f
    obtain ⟨t,ts,tc,g,hg⟩ := hN V s size f
    obtain ⟨u,ut,uc,c,hc⟩ := fiber t g m (by omega)
    refine ⟨u,ut.trans ts,uc,c,?_⟩
    intro l len inc mem
    cases l with
    | nil => simp at len
    | cons x l =>
      have hx := mem x List.mem_cons_self
      obtain ⟨lt,inc⟩ := List.pairwise_cons.mp inc
      exact (hg x (ut hx) l (Nat.succ.inj len) inc
        fun y hy => ⟨lt y hy,ut (mem y (List.mem_cons_of_mem _ hy))⟩).trans (hc _ hx)

end OrdinalMST.Priority.Ramsey
