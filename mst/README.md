# Ordinal Kruskal in Lean

Open [Statements.lean](Statements.lean) for the definitions and theorem statements. Sections 9 and 10 cover fixed priorities. [Walkthrough.lean](Walkthrough.lean) introduces the general theorem.

| Result | Lean entry point | Status |
|---|---|---|
| Every legal scan in a general pseudometric | [GeneralMetric.lean](OrdinalMST/General/GeneralMetric.lean) | Proved, including the refined bound |
| Strictly convex normed planes, including Euclidean | [Plane.lean](OrdinalMST/Plane/Plane.lean) and [Euclidean.lean](OrdinalMST/Plane/Euclidean.lean) | Proved, $3M-2\Delta$ |
| Shortest paths in planar networks | [PlanarNetwork.lean](OrdinalMST/Network/PlanarNetwork.lean) | Proved, $3M$ for all vertices or a subset with strict rows |
| Fixed-priority lower bound approaching $2$ | [Theorem.lean](OrdinalMST/Priority/Binary/Theorem.lean) | Proved for all sufficiently large sizes, with all distances distinct |
| Fixed-priority lower bound approaching $118/55$ | [Theorem.lean](OrdinalMST/Priority/Force/Theorem.lean) | Proved for every fixed priority on sufficiently many labels. See the [lower-bound guide](OrdinalMST/Priority/README.md). |

Here $M$ is the minimum spanning tree cost and $\Delta$ is the metric diameter.

## Source folders

* [Core](OrdinalMST/Core/) defines the ranking profile, scan, forest, spanning trees and MST comparison. The upper and lower bounds share these definitions.
* [General](OrdinalMST/General/) contains the general theorem and the star comparison. Its subfolders separate [chains](OrdinalMST/General/Chains/), [runs](OrdinalMST/General/Runs/), [windows](OrdinalMST/General/Windows/) and [potential estimates](OrdinalMST/General/Potential/).
* [Plane](OrdinalMST/Plane/) contains the face argument, sweep, geometric drawing and plane theorems. [Network](OrdinalMST/Network/) uses the drawing and face results to analyze shortest paths.
* [Priority](OrdinalMST/Priority/) contains the priority rule, strict perturbation and cost comparisons. [Binary](OrdinalMST/Priority/Binary/) gives a separate finite-size bound. For the five-arm theorem, [Labels](OrdinalMST/Priority/Labels/) reduces priorities to two cases, [Arms](OrdinalMST/Priority/Arms/) defines the metrics and costs, and [Force](OrdinalMST/Priority/Force/) proves the required acceptances at all depths.

## General metrics

For any legal scan on a nonempty finite pseudometric space, let $T$ denote the accepted edges, $S$ a connected comparison graph and $\Delta$ the diameter. The checked inequality is

$$
d(T) \le 5.63255\, d(S) - 2.30649\,\Delta.
$$

The theorem holds for zero distances, independent tie breaking, and any relative order of disjoint pairs consistent with the incident comparisons. The cost formulation also covers $\mathrm{MST}=0$.

### General theorem statements

All declarations in the table are in the `OrdinalMST` namespace.

| Declaration | Conclusion |
|---|---|
| [Profile.simultaneous](OrdinalMST/General/Ordinal.lean) | For each ranking profile there is one output, fixed before the compatible metric is chosen. For every compatible pseudometric this output is a spanning tree satisfying the bound against every MST. |
| [Scan.general_approximation](OrdinalMST/General/GeneralMetric.lean) | Every legal scan returns a spanning tree satisfying the displayed bound against any supplied MST. |
| [Scan.comparison](OrdinalMST/General/GeneralMetric.lean) | The same cost inequality holds for every connected comparison edge list. |
| [Scan.exists_comparison](OrdinalMST/General/GeneralMetric.lean) | An optimum exists and the output satisfies the inequality. |
| [RootedTree.refined](OrdinalMST/General/GeneralMetric.lean) | The stronger bound retains the sum $A$ of first steps and the chord sum $B$. |
| [Scan.star_mono](OrdinalMST/General/Star.lean) | Each site-centered star dominates the output in total cost after applying any monotone function nonnegative at zero to all edge lengths. |

The general approximation statements require no caller-supplied trace, area estimate, or auxiliary geometric construction. Some intermediate results expose those hypotheses to separate independent parts of the proof. The entry point for the unconditional comparison is [GeneralMetric.lean](OrdinalMST/General/GeneralMetric.lean).

## Build and audit

The project pins Lean and Mathlib to `v4.24.0`. With Lean's toolchain manager, Git and Lake available, run the following from this directory.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean Statements.lean
lake env lean Walkthrough.lean
```

For the five-arm lower bound alone, use `lake build OrdinalMST.Priority.Force.Theorem`. For the binary construction, use `lake build OrdinalMST.Priority.Binary.Theorem`.

The first command retrieves precompiled Mathlib dependencies. On the original Windows workspace, [check.ps1](check.ps1) also detects the workspace-local Lean distribution and runs the build and audit. It restores the working directory and the process search path afterwards.

[Audit.lean](Audit.lean) examines imported project declarations, including private ones, for placeholder terms and project axioms. It checks the transitive axiom dependencies of the main results against `propext`, `Classical.choice` and `Quot.sound`, prints the theorem signatures and checks the upper and lower bounds again using explicit edge sums. The last example expands the five-arm theorem and also checks that the output is a spanning tree. The audit is separate from `lake build`.

## Proof of the general upper bound

| Proof component | Modules and method |
|---|---|
| Input and output | [Rank](OrdinalMST/Core/Rank.lean), [Enumeration](OrdinalMST/Core/Enumeration.lean), [Merges](OrdinalMST/General/Runs/Merges.lean) and [Ordinal](OrdinalMST/General/Ordinal.lean) construct a common order. A strict comparison gives strict inclusion of predecessor sets. An index of the unordered pair resolves equal predecessor counts. |
| Kruskal forest | [Labels](OrdinalMST/Core/Labels.lean), [Scan](OrdinalMST/Core/Scan.lean), [Spanning](OrdinalMST/Core/Spanning.lean), [Orient](OrdinalMST/General/Chains/Orient.lean) and [MSTExists](OrdinalMST/Core/MSTExists.lean) connect earlier-pair reachability to accepted edges, account for rejected pairs, prove that every output edge is a bridge, and construct a minimizing comparator. |
| Chain geometry | [Projection](OrdinalMST/General/Chains/Projection.lean), [Progress](OrdinalMST/General/Chains/Progress.lean) and [Paths](OrdinalMST/General/Chains/Paths.lean) choose farthest descendants, assign incoming edges, prove the chord and attachment budgets, and locate live representatives. |
| Shortening | [Shortening](OrdinalMST/General/Runs/Shortening.lean), [Height](OrdinalMST/General/Potential/Height.lean) and [RunHistory](OrdinalMST/General/Potential/RunHistory.lean) prove the interval invariants, finite termination, area growth and energy bounds. Finite differences replace differentiation of the inverse height function. |
| One arm | [Envelope](OrdinalMST/General/Windows/Envelope.lean), [CommonMesh](OrdinalMST/General/Windows/CommonMesh.lean), [Depth](OrdinalMST/General/Windows/Depth.lean), [Balance](OrdinalMST/General/Windows/Balance.lean) and [CompleteArm](OrdinalMST/General/Windows/CompleteArm.lean) use exact weighted sums on finite partitions. The partitions include all relevant breakpoints of the affine pieces. The one-arm theorem is specialized to the retained runs with singleton boundaries required by this proof. |
| Merge price | [TwoArms](OrdinalMST/General/Windows/TwoArms.lean), [Source](OrdinalMST/General/Windows/Source.lean) and [RunWindows](OrdinalMST/General/Runs/RunWindows.lean) combine the two bounds, charge possible overlap, and handle the alternative source. |
| Component updates | [RunJoin](OrdinalMST/General/Runs/RunJoin.lean), [Fuse](OrdinalMST/General/Runs/Fuse.lean), [Regroup](OrdinalMST/General/Runs/Regroup.lean) and [Local](OrdinalMST/General/Runs/Local.lean) construct the updates on surviving intervals and lift them to the actual scan. The induction on the number of intervals ends when both exterior neighbors lie outside the component or an end is virtual. |
| Potential and constants | [Concat](OrdinalMST/General/Potential/Concat.lean), [Potential](OrdinalMST/General/Potential/Potential.lean), [Resources](OrdinalMST/General/Potential/Resources.lean), [Trace](OrdinalMST/General/Potential/Trace.lean) and [Accounting](OrdinalMST/General/Potential/Accounting.lean) prove the local expenditures, telescoping argument and numerical bounds. |

### Differences from the exposition

* **Labels.** For a site in the selected component, take the maximum incident length among pairs with rank at most the current rank, capped at the merge price. This gives the label implications directly.
* **Local coordinates.** Runs may be shortened independently. Joining two runs translates one coordinate system into the other and proves that cross distances remain covered.
* **Constants.** The formal proof uses the exact rational end coefficient $1.550696$, slightly larger than the radical in the draft. The join inequality and final rounding are both checked. For a tree rooted at a diameter endpoint the stronger bound is $5.63255M-0.21199B-2.09450\Delta-1.55069A$.
* **Scope.** The ordinal construction is a mathematical function using classical choice. The proof concerns the cost guarantee. It does not certify an executable implementation, the SCC sorting code or its runtime.
