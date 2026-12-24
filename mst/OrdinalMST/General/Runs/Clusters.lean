import OrdinalMST.General.General

/-!
# Reducing a global realization to the update of two components

A local rule describes which lists of runs and pieces represent one
component. It needs to handle two disjoint components in isolation.
The global ordering, the other components, and all rejected edges are
handled outside the rule.
-/

noncomputable section

namespace OrdinalMST
open scoped Classical

variable {V : Type*} [PseudoMetricSpace V]

structure Cluster (V : Type*) [PseudoMetricSpace V] where
  side : V → Prop
  live : List Run
  parts : List (Piece V)

namespace Cluster

def block (root : V) (c : Cluster V) : Block := ⟨decide (c.side root), c.live⟩

def apart (a b : Cluster V) := ∀ v, a.side v → ¬ b.side v

def Partition (R : V → V → Prop) (cs : List (Cluster V)) : Prop :=
  (∀ c ∈ cs, ∀ v, c.side v → c.side = R v) ∧
  (∀ v, ∃ c ∈ cs, c.side v) ∧ cs.Pairwise apart

theorem apart_symm {a b : Cluster V} (h : apart a b) : apart b a :=
  fun v h₁ h₂ => h v h₂ h₁

theorem Partition.perm {cs ds : List (Cluster V)} {R : V → V → Prop}
    (h : Partition R cs) (hp : cs.Perm ds) : Partition R ds := by
  refine ⟨fun c hc => h.1 _ (hp.mem_iff.mpr hc), ?_, ?_⟩
  · intro x
    obtain ⟨c,hc,hx⟩ := h.2.1 x
    exact ⟨c,hp.mem_iff.mp hc,hx⟩
  · exact (hp.pairwise_iff apart_symm).mp h.2.2

theorem front {c : Cluster V} {cs : List (Cluster V)} (h : c ∈ cs) :
    ∃ ds, cs.Perm (c :: ds) := by
  obtain ⟨as,bs,rfl⟩ := List.append_of_mem h
  exact ⟨as ++ bs, List.perm_middle⟩

theorem extract {σ : Scan V} {x y : V} {cs : List (Cluster V)}
    (acc : Accepted σ.rank x y) (hp : Partition (Before σ.rank (σ.rank x y)) cs) :
    ∃ a b ds, cs.Perm (a :: b :: ds) ∧ a.side = Before σ.rank (σ.rank x y) x ∧
      b.side = Before σ.rank (σ.rank x y) y := by
  obtain ⟨a,ha,hx⟩ := hp.2.1 x
  obtain ⟨b,hb,hy⟩ := hp.2.1 y
  have ea := hp.1 _ ha _ hx
  have eb := hp.1 _ hb _ hy
  obtain ⟨ds,hd⟩ := front ha
  have hbd : b ∈ ds := by
    rcases List.mem_cons.mp (hd.mem_iff.mp hb) with he | h
    · rw [he, ea] at hy
      exact False.elim (acc hy)
    · exact h
  obtain ⟨fs,hf⟩ := front hbd
  exact ⟨a,b,fs,hd.trans (List.Perm.cons _ hf), ea, eb⟩

theorem combine {σ : Scan V} {x y : V} {a b c : Cluster V} {ds : List (Cluster V)}
    (acc : Accepted σ.rank x y)
    (hp : Partition (Before σ.rank (σ.rank x y)) (a :: b :: ds))
    (ea : a.side = Before σ.rank (σ.rank x y) x)
    (eb : b.side = Before σ.rank (σ.rank x y) y)
    (ec : c.side = fun i => a.side i ∨ b.side i) :
    Partition (Before σ.rank (σ.rank x y+1)) (c :: ds) := by
  obtain ⟨ad,pair⟩ := List.pairwise_cons.mp hp.2.2
  obtain ⟨bd,pd⟩ := List.pairwise_cons.mp pair
  have cd : ∀ d ∈ ds, apart c d := by
    intro d hd i hi
    rw [ec] at hi
    exact Or.elim hi (ad _ (List.mem_cons_of_mem _ hd) i) (bd _ hd i)
  refine ⟨?_, ?_, List.pairwise_cons.mpr ⟨cd,pd⟩⟩
  · intro d hd i hi
    rcases List.mem_cons.mp hd with rfl | h
    · have he : d.side = Before σ.rank (σ.rank x y+1) x := by
        rw [ec,ea,eb]
        exact funext fun j => propext (component_merge σ.legal σ.distinct acc.ne j).symm
      rw [he] at hi ⊢
      exact funext fun j => propext ⟨fun e => (hi.symm σ.legal).trans e, hi.trans⟩
    · have hx : ¬ Before σ.rank (σ.rank x y) i x := fun hix =>
        ad _ (List.mem_cons_of_mem _ h) i (ea.symm ▸ hix.symm σ.legal) hi
      have hy : ¬ Before σ.rank (σ.rank x y) i y := fun hiy =>
        bd _ h i (eb.symm ▸ hiy.symm σ.legal) hi
      rw [hp.1 d (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) i hi]
      exact funext fun j => propext (component_unchanged σ.legal σ.distinct acc.ne hx hy j).symm
  · intro v
    obtain ⟨d,hd,hv⟩ := hp.2.1 v
    rcases List.mem_cons.mp hd with rfl | h
    · exact ⟨c,List.mem_cons_self,by rw [ec]; exact Or.inl hv⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨c,List.mem_cons_self,by rw [ec]; exact Or.inr hv⟩
    exact ⟨d,List.mem_cons_of_mem _ h,hv⟩

end Cluster

namespace RootedTree

variable [Fintype V] (T : RootedTree V)

def atom (v : V) : Cluster V :=
  ⟨Eq v, if v = T.root then [] else [T.single v],
          if v = T.root then [] else [T.firstPiece v]⟩

def atoms : List (Cluster V) := (T.root :: T.sites.toList).map T.atom

def erase (cs : List (Cluster V)) := cs.map (Cluster.block T.root)

theorem atoms_partition : Cluster.Partition Eq T.atoms := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc v hv
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hc
    change u = v at hv
    rw [hv]
    rfl
  · intro v
    refine ⟨T.atom v, List.mem_map.mpr ⟨v, ?_, rfl⟩, rfl⟩
    by_cases h : v = T.root
    · exact List.mem_cons.mpr (Or.inl h)
    · exact List.mem_cons.mpr (Or.inr (Finset.mem_toList.mpr (T.mem_sites.mpr h)))
  · have hn : (T.root :: T.sites.toList).Nodup :=
      List.nodup_cons.mpr ⟨fun h => (T.mem_sites.mp (Finset.mem_toList.mp h)) rfl,
        Finset.nodup_toList _⟩
    apply List.pairwise_map.mpr
    exact hn.imp (fun {a b} h i hi hj => h ((show a = i from hi).trans (show b = i from hj).symm))

theorem erase_atoms : T.erase T.atoms = T.initial := by
  simp only [erase, atoms, initial, List.map_cons, List.map_map]
  congr 1
  · simp [atom, Cluster.block]
  · apply List.map_congr_left
    intro v hv
    have hn := T.mem_sites.mp (Finset.mem_toList.mp hv)
    simp [atom, Cluster.block, hn]

theorem parts_atoms : T.atoms.flatMap Cluster.parts = T.pieces := by
  simp only [atoms, pieces, List.map_cons, List.flatMap_cons, show (T.atom T.root).parts = []
    from by simp [atom], List.nil_append]
  have aux : ∀ vs : List V, (∀ v ∈ vs, v ≠ T.root) →
      (vs.map T.atom).flatMap Cluster.parts = vs.map T.firstPiece := by
    intro vs
    induction vs with
    | nil => exact fun _ => rfl
    | cons v vs ih =>
      intro h
      have he : (T.atom v).parts = [T.firstPiece v] := by
        simp [atom, h v List.mem_cons_self]
      simp only [List.map_cons, List.flatMap_cons, he,
        ih (fun w hw => h w (List.mem_cons_of_mem _ hw)), List.singleton_append]
  exact aux _ fun v hv => T.mem_sites.mp (Finset.mem_toList.mp hv)

end RootedTree
end OrdinalMST

end
