import Mathlib.Topology.MetricSpace.Defs
import OrdinalMST.Plane.PlaneLune
import Mathlib.Data.Fintype.EquivFin

/-! # Nearest-site regions in a shortest path metric

The network weights are separate from the metric on its vertices. A
distance must be attained by a walk, and no edge can beat the distance
of its endpoints. Together with the triangle inequality these conditions
characterize weighted shortest path distances.
-/
noncomputable section
namespace OrdinalMST.Plane
open scoped Classical

variable {N V : Type*} {B : Finset (N × N)} {length : N × N → ℝ}

/-- Edge orientations only identify the stored length. Both directions are allowed. -/
inductive Route (B : Finset (N × N)) (length : N × N → ℝ) : N → N → ℝ → Prop
  | stop (u : N) : Route B length u u 0
  | next {u v t : N} {c : ℝ} {e : N × N} : e ∈ B → (e = (u,v) ∨ e = (v,u)) →
      Route B length v t c → Route B length u t (length e + c)

structure Shortest [MetricSpace N] (B : Finset (N × N)) (length : N × N → ℝ) : Prop where
  positive : ∀ e ∈ B, 0 < length e
  lower : ∀ e ∈ B, dist e.1 e.2 ≤ length e
  attained : ∀ u v : N, Route B length u v (dist u v)

def StrictRows (V : Type*) [MetricSpace V] :=
  ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k → dist i j ≠ dist i k

variable [MetricSpace N]

theorem Route.lower (net : Shortest B length) {u v : N} {c : ℝ} (h : Route B length u v c) :
    dist u v ≤ c := by
  induction h with
  | stop => simp
  | @next x y z c e he dir _ ih =>
    have bound := net.lower e he
    have step : dist x y ≤ length e := by
      rcases dir with rfl|rfl
      · exact bound
      · exact (dist_comm x y).le.trans bound
    exact (dist_triangle _ y _).trans (add_le_add step ih)

theorem Shortest.advance (net : Shortest B length) (u t : N) (ne : u ≠ t) :
    ∃ v : N, ((u,v) ∈ B ∨ (v,u) ∈ B) ∧ dist u v + dist v t = dist u t ∧
      dist v t < dist u t := by
  have aux {a b : N} {c : ℝ} (r : Route B length a b c) (hd : c = dist a b) (hn : a ≠ b) :
      ∃ v, ((a,v) ∈ B ∨ (v,a) ∈ B) ∧ dist a v + dist v b = dist a b ∧ dist v b < dist a b := by
    cases r with
    | stop => exact (hn rfl).elim
    | @next _ y _ k e he dir rest =>
      have step : dist a y ≤ length e := by
        rcases dir with rfl|rfl
        · exact net.lower _ he
        · exact (dist_comm _ _).le.trans (net.lower _ he)
      have bound := rest.lower net
      refine ⟨y,by rcases dir with rfl|rfl <;> simp [he],
        le_antisymm ?_ (dist_triangle a y b), ?_⟩
      · linarith
      · linarith [net.positive e he]
  exact aux (net.attained u t) rfl ne

/-- Ties are resolved by one common priority. The contraction only uses
these regions in the analysis of network distances. -/
structure Regions (P : V → N) where
  pick : N → V
  near : ∀ u i, dist u (P (pick u)) ≤ dist u (P i)
  along : ∀ u v, dist u v + dist v (P (pick u)) = dist u (P (pick u)) → pick v = pick u

theorem regions [Fintype V] [Nonempty V] (P : V → N) : Nonempty (Regions P) := by
  let pr := Fintype.equivFin V
  have best (u : N) : ∃ x : V, (∀ i, dist u (P x) ≤ dist u (P i)) ∧
      ∀ i, dist u (P i) = dist u (P x) → pr x ≤ pr i := by
    obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ (fun i => dist u (P i)) Finset.univ_nonempty
    let F := Finset.univ.filter (fun i => dist u (P i) = dist u (P a))
    obtain ⟨x,hx,hm⟩ := Finset.exists_min_image F pr ⟨a,by simp [F]⟩
    have eq := (Finset.mem_filter.mp hx).2
    exact ⟨x,fun i => eq.le.trans (ha i (Finset.mem_univ _)),fun i hi =>
      hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi.trans eq⟩)⟩
  choose p near tie using best
  refine ⟨⟨p,near,?_⟩⟩
  intro u v h
  have t := dist_triangle u v (P (p v))
  have a := near v (p u)
  have b := near u (p v)
  exact pr.injective (le_antisymm (tie v (p u) (by linarith)) (tie u (p v) (by linarith)))

variable {P : V → N}

def inner (B : Finset (N × N)) (π : N → V) :=
  B.filter (fun f => π f.1 = π f.2)

theorem Regions.fixed (reg : Regions P) (inj : Function.Injective P) (i : V) :
    reg.pick (P i) = i := by
  have h := reg.near (P i) i
  rw [dist_self] at h
  exact inj (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

theorem Regions.connected [Fintype N] (reg : Regions P) (net : Shortest B length) (u : N) :
    EdgesReach (inner B reg.pick).toList u (P (reg.pick u)) := by
  let A := Finset.univ.filter (fun v => ¬ EdgesReach (inner B reg.pick).toList v (P (reg.pick v)))
  by_contra no
  obtain ⟨v,hv,min⟩ := Finset.exists_min_image A (fun v => dist v (P (reg.pick v)))
    ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩⟩
  have bad := (Finset.mem_filter.mp hv).2
  have ne : v ≠ P (reg.pick v) := fun eq => bad (by rw [← eq]; exact .refl)
  obtain ⟨w,hw,line,lt⟩ := net.advance _ _ ne
  have eq := reg.along v w line
  have good : EdgesReach (inner B reg.pick).toList w (P (reg.pick w)) := by
    by_contra hn
    have h := min w (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    rw [eq] at h
    exact lt.not_ge h
  rw [eq] at good
  apply bad
  refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ?_) good
  rcases hw with h|h
  · exact Or.inl (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨h,eq.symm⟩))
  · exact Or.inr (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨h,eq⟩))

end OrdinalMST.Plane
end
