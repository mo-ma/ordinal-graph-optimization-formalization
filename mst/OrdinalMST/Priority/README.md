# Lower bounds for fixed-priority ordinal Kruskal

[Arms.lower_bound](Force/Theorem.lean) proves the five-arm lower bound. [approaching_two](Binary/Theorem.lean) gives a separate binary construction with an explicit size threshold. Both use the same [scan and output](../Core/Model.lean) and [MST definition](../Core/Optimum.lean) as the upper bounds.

## What the five-arm theorem says

For every $\varepsilon>0$ there is an $N$ such that for every $n\ge N$ and every fixed priority on the labeled pairs, some metric on those labels has all distances distinct and forces cost greater than $(118/55-\varepsilon)M$. Here $M$ is the optimum. The metric may depend on the priority. An order chosen after seeing the rows falls outside this result.

* In [Rule.lean](Rule.lean), `Fixed` specifies symmetric numbers, distinct on different unordered pairs. Lower numbers win. `Ready` checks all shorter incident edges at one endpoint. `Follows` requires the pair being processed to beat every later pair ready at both endpoints. `exists_scan` proves existence.
* In [Instance.lean](Instance.lean), `Hard p r` includes a strict metric, a scan following $p$, and an MST. Its inequality holds for **every** such scan and every MST. [Perturb.lean](Perturb.lean) realizes integer distances with a symmetric tie order and arbitrarily small additive error per edge.
* For every $n\ge 2^{h+1}$, [binary_bound](Binary/Theorem.lean) proves the inequality for any nonnegative $r<2(h+1)/(h+2)$. The proof chooses the highest-priority crossing at each [split](Binary/Choose.lean). The [row comparisons](Binary/Rows.lean) force its [acceptance](Binary/Forcing.lean) even when the scan interleaves different subtrees. [Leaf.lean](Binary/Leaf.lean) handles extra labels.

The binary proof uses the crossing length $L+\max\{d(x,a),d(y,b)\}$ for two children of diameter $L$. This gives the same cheap and expensive costs as the capped sum in the original working note. Only this proof needs every vertex to have a partner at the diameter.

## Five-arm construction

| Part | Lean files |
|---|---|
| Finite Ramsey theorem, reduction on disjoint pairs to minimum or maximum endpoint priority, and the predecessor argument for a competing pair | [Ramsey.lean](Labels/Ramsey.lean), [Canonical.lean](Labels/Canonical.lean), [Guards.lean](Labels/Guards.lean) |
| Three consecutive blocks, half-scale join, two rows of bridges and diameter | [Line.lean](Arms/Line.lean), [Third.lean](Arms/Third.lean), [Five.lean](Arms/Five.lean) |
| Recursive sites, distances and required expensive connections | [Seed.lean](Arms/Seed.lean), [Links.lean](Arms/Links.lean), [Bridges.lean](Arms/Bridges.lean), [Assembly.lean](Arms/Assembly.lean) |
| How accepted representatives imply charges and a comparison graph, allowing multiple copies of each site | [Layout.lean](Arms/Layout.lean), [Copies.lean](Arms/Copies.lean), [Accounting.lean](Accounting.lean) |
| Exact cost recurrences, strict gap allowing one extra unit of comparison cost, and passage to every sufficiently large size | [Costs.lean](Arms/Costs.lean), [Padding.lean](Padding.lean), [Reduction.lean](Arms/Reduction.lean) |

The formalization uses integer scales and explicit distance formulas. In particular the three-copy seed uses the same maximum formula as the links in the arms. The paper uses shortest paths in its seed. The two seed metrics can differ away from the named pairs. The formalization proves the triangle inequalities and the required costs directly. In `design h j`, the seed has $h+1$ rounds so that a center exists. The five-arm step is repeated $j$ times.

## Forcing the expensive pairs

[Arms.Forcing](Arms/Reduction.lean) asks for one label count at each depth that works for both canonical priority orders. [Arms.forcing](Force/Theorem.lean) supplies it. A label maps to a site, and several labels may map to the same site. Every prescribed site pair must have an accepted representative in every compatible order. The two rules may use different assignments of the same number of labels.

| Step | Where to read |
|---|---|
| Express a local run with integer priority levels and restrict it to a subblock | [Run.lean](Force/Run.lean), [Cover.lean](Force/Cover.lean) |
| Force both tip links along a row of three blocks and iterate the seed | [Row.lean](Force/Row.lean), [Tip.lean](Force/Tip.lean), [Bounds.lean](Force/Bounds.lean), [SeedStep.lean](Force/SeedStep.lean) |
| Force the crossing between the seed and the half-scale block | [Hub.lean](Force/Hub.lean), [Port.lean](Force/Port.lean) |
| Force each bridge between adjacent arms and retain the internal acceptances | [Rail.lean](Force/Rail.lean), [Prefix.lean](Force/Prefix.lean), [Across.lean](Force/Across.lean), [Arm.lean](Force/Arm.lean) |
| Choose the priority levels for both rules and repeat at every depth | [Bands.lean](Force/Bands.lean), [Frame.lean](Force/Frame.lean), [Assign.lean](Force/Assign.lean), [Recursion.lean](Force/Recursion.lean) |
| Sort the levels into distinct labels and apply the reduction | [Sort.lean](Force/Sort.lean), [Theorem.lean](Force/Theorem.lean) |

The formal proof reuses designated copies where the row comparisons permit it. A spare label at the recursive tip can move freely under the minimum rule. Under the maximum rule, the bridge and center copies alternate in arm order. Internal pairs tied at the length of an expensive bridge receive later tags. [Shield.lean](Force/Shield.lean) and [Inside.lean](Force/Inside.lean) isolate the internal comparisons needed before each crossing.

The final perturbation separates all unordered pair distances, including distances between copies. [Statements.lean](../../Statements.lean) gives the theorem and its input definitions. [Audit.lean](../../Audit.lean) checks its dependencies and restates the inequality using sums of actual edge lengths.
