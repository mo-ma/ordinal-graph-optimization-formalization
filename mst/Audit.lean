import OrdinalMST
import Lean.Util.CollectAxioms

/-!
Run from the project root with `lake env lean Audit.lean`.
The project check includes private declarations and the bodies of definitions.
The dependency check also visits external libraries transitively for key results.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut theorems := 0
  for name in env.header.moduleNames, mod in env.header.moduleData do
    if (`OrdinalMST).isPrefixOf name then
      modules := modules + 1
      for ci in mod.constants do
        if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any Expr.hasSorry then
          throwError "Placeholder in {ci.name}"
        match ci with
        | .axiomInfo .. => throwError "Project axiom {ci.name}"
        | .thmInfo .. => theorems := theorems + 1
        | _ => pure ()
  unless modules > 1 do throwError "Missing imported project modules"
  logInfo m!"Inspected {modules} project modules and {theorems} theorem declarations."
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[``OrdinalMST.Profile.simultaneous,
             ``OrdinalMST.Scan.general_approximation,
             ``OrdinalMST.Scan.comparison,
             ``OrdinalMST.Scan.exists_comparison,
             ``OrdinalMST.RootedTree.refined,
             ``OrdinalMST.Window.oneArm,
             ``OrdinalMST.RootedTree.realized,
             ``OrdinalMST.Scan.spanning,
             ``OrdinalMST.Scan.exists_mst,
             ``OrdinalMST.Scan.star_mono,
             ``OrdinalMST.Scan.strict_plane,
             ``OrdinalMST.Scan.euclidean_plane,
             ``OrdinalMST.Profile.strict_plane,
             ``OrdinalMST.Profile.euclidean_plane,
             ``OrdinalMST.Scan.planar_network,
             ``OrdinalMST.Scan.planar_all,
             ``OrdinalMST.Scan.planar_sites,
             ``OrdinalMST.Profile.planar_network,
             ``OrdinalMST.Priority.exists_scan,
             ``OrdinalMST.Priority.realize,
             ``OrdinalMST.Priority.binary_bound,
             ``OrdinalMST.Priority.approaching_two,
             ``OrdinalMST.Priority.Ramsey.homogeneous,
             ``OrdinalMST.Priority.canonical_labels,
             ``OrdinalMST.Priority.precedes_of_guard,
             ``OrdinalMST.Priority.local_of_scan,
             ``OrdinalMST.Priority.lift_accepted,
             ``OrdinalMST.Priority.Local.before,
             ``OrdinalMST.Priority.accepted_of_cut,
             ``OrdinalMST.Priority.Arms.Arrangement.extend,
             ``OrdinalMST.Priority.Arms.gap,
             ``OrdinalMST.Priority.Arms.design,
             ``OrdinalMST.Priority.Arms.Layout.account,
             ``OrdinalMST.Priority.Arms.FirstSeed.arrangement,
             ``OrdinalMST.Priority.Arms.lower_of_forcing,
             ``OrdinalMST.Priority.Arms.Force.devices,
             ``OrdinalMST.Priority.Arms.Force.toArrangement,
             ``OrdinalMST.Priority.Arms.forcing,
             ``OrdinalMST.Priority.Arms.lower_bound,
             ``OrdinalMST.Plane.bound_of_faces,
             ``OrdinalMST.Plane.faces_of_sweep,
             ``OrdinalMST.Plane.contract,
             ``OrdinalMST.Plane.mst_lens,
             ``OrdinalMST.Plane.straight,
             ``OrdinalMST.Plane.axes,
             ``OrdinalMST.Plane.Planar.integrate,
             ``OrdinalMST.Plane.Route.lower,
             ``OrdinalMST.RootedTree.LocalRules.realizes,
             ``OrdinalMST.Shortening.Active.repack_two,
             ``OrdinalMST.Window.Arm.excess_budget,
             ``OrdinalMST.Window.Arm.exists_loss_exchange] do
    let axioms ← collectAxioms n
    for a in axioms do
      unless allowed.contains a do throwError "Unexpected dependency of {n} on {a}"
    logInfo m!"{n} uses {axioms}"

#check OrdinalMST.Profile.simultaneous
#check OrdinalMST.Scan.general_approximation
#check OrdinalMST.Scan.comparison
#check OrdinalMST.Scan.exists_comparison
#check OrdinalMST.RootedTree.refined
#check OrdinalMST.Scan.strict_plane
#check OrdinalMST.Scan.euclidean_plane
#check OrdinalMST.Profile.strict_plane
#check OrdinalMST.Profile.euclidean_plane
#check OrdinalMST.Scan.planar_network
#check OrdinalMST.Scan.planar_all
#check OrdinalMST.Scan.planar_sites
#check OrdinalMST.Profile.planar_network
#check OrdinalMST.Priority.exists_scan
#check OrdinalMST.Priority.realize
#check OrdinalMST.Priority.binary_bound
#check OrdinalMST.Priority.approaching_two
#check OrdinalMST.Priority.Ramsey.homogeneous
#check OrdinalMST.Priority.canonical_labels
#check OrdinalMST.Priority.precedes_of_guard
#check OrdinalMST.Priority.Arms.gap
#check OrdinalMST.Priority.Arms.design
#check OrdinalMST.Priority.Arms.Layout.account
#check OrdinalMST.Priority.Arms.lower_of_forcing
#check OrdinalMST.Priority.Arms.forcing
#check OrdinalMST.Priority.Arms.lower_bound

/-- Restate the result with the paper's decimal constants and the sums
of actual edge lengths, independently of the edgeCost notation. -/
example {V : Type*} [Fintype V] [PseudoMetricSpace V] [Nonempty V]
    (σ : OrdinalMST.Scan V) (S : List (V × V))
    (hc : ∀ x y, OrdinalMST.EdgesReach S x y) :
    (σ.output.map (fun e => dist e.1 e.2)).sum ≤
    5.63255 * (S.map (fun e => dist e.1 e.2)).sum - 2.30649 * OrdinalMST.diameter V := by
  have bound := σ.comparison hc
  unfold OrdinalMST.edgeCost at bound
  norm_num at bound ⊢
  linarith only [bound]

/-- A finite set of points in the actual Euclidean plane. The embedding is
the subtype inclusion. No graph, face or drawing hypotheses are supplied. -/
example (points : Finset (EuclideanSpace ℝ (Fin 2))) [Nonempty ↥points]
    (σ : OrdinalMST.Scan ↥points) (s : List (↥points × ↥points))
    (mst : OrdinalMST.IsMST s) :
    OrdinalMST.IsSpanningTree σ.output ∧
    (σ.output.map (fun e => dist e.1 e.2)).sum ≤
      3 * (s.map (fun e => dist e.1 e.2)).sum - 2 * OrdinalMST.diameter ↥points :=
  σ.euclidean_plane mst (fun v => v.val) (fun _ _ => rfl)

/-- Independent expansion of the unconditional lower bound. The fixed
priority is chosen first. Strictness applies to all unordered pairs. -/
example (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin n → Fin n → ℕ,
      (∀ x y, p x y = p y x) → OrdinalMST.DistinctRanks p →
      ∃ m : MetricSpace (Fin n), letI := m;
        (∀ {i j x y : Fin n}, i ≠ j → x ≠ y → dist i j = dist x y →
          (i = x ∧ j = y) ∨ (i = y ∧ j = x)) ∧
        (∃ σ : OrdinalMST.Scan (Fin n), OrdinalMST.Priority.Follows p σ) ∧
        (∃ S : List (Fin n × Fin n), OrdinalMST.IsMST S) ∧
        ∀ σ : OrdinalMST.Scan (Fin n), OrdinalMST.Priority.Follows p σ →
          ∀ S : List (Fin n × Fin n), OrdinalMST.IsMST S →
          (2 - ε) * (S.map (fun e => dist e.1 e.2)).sum <
            (σ.output.map (fun e => dist e.1 e.2)).sum := by
  obtain ⟨N,hn⟩ := OrdinalMST.Priority.approaching_two ε pos
  exact ⟨N, fun n h p s d => hn n h p ⟨s,d⟩⟩

/-- The five-arm bound, with edge sums and the order of all quantifiers explicit. The fixed
priority is chosen first. Strictness applies to all unordered pairs. -/
example (ε : ℝ) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ p : Fin n → Fin n → ℕ,
      (∀ x y, p x y = p y x) → OrdinalMST.DistinctRanks p →
      ∃ m : MetricSpace (Fin n), letI := m;
        (∀ {i j x y : Fin n}, i ≠ j → x ≠ y → dist i j = dist x y →
          (i = x ∧ j = y) ∨ (i = y ∧ j = x)) ∧
        (∃ σ : OrdinalMST.Scan (Fin n), OrdinalMST.Priority.Follows p σ) ∧
        (∃ S : List (Fin n × Fin n), OrdinalMST.IsMST S) ∧
        ∀ σ : OrdinalMST.Scan (Fin n), OrdinalMST.Priority.Follows p σ →
          OrdinalMST.IsSpanningTree σ.output ∧
          ∀ S : List (Fin n × Fin n), OrdinalMST.IsMST S →
          (118/55 - ε) * (S.map (fun e => dist e.1 e.2)).sum <
            (σ.output.map (fun e => dist e.1 e.2)).sum := by
  obtain ⟨N,hn⟩ := OrdinalMST.Priority.Arms.lower_bound ε pos
  refine ⟨N,?_⟩
  intro n h p s d
  obtain ⟨m,strict,run,opt,bound⟩ := hn n h p ⟨s,d⟩
  letI := m
  exact ⟨m,strict,run,opt,fun σ hp => ⟨σ.spanning,bound σ hp⟩⟩
