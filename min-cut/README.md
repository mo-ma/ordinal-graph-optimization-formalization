# Lean verification of the 7/4 bound for 0-decisive voting

The proof is self-contained in `OrdinalVoting.lean` apart from mathlib. The project pins Lean 4.19.0 and mathlib at revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The manifest pins transitive dependencies.

## Reproduce the check

With Git and Lean's toolchain manager Elan installed, run these commands from the `min-cut` directory. The first command fetches the required mathlib cache. It needs network access.

```sh
lake exe cache get Mathlib.Analysis.Convex.Topology Mathlib.Topology.Order.Compact Mathlib.Data.Real.Basic Mathlib.Data.Finset.Max Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Algebra.BigOperators.Ring.Finset Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp
lake env lean -DwarningAsError=true OrdinalVoting.lean
```

The second command checks the source from scratch. It should exit successfully and print five axiom reports. Each should list only `propext`, `Classical.choice`, and `Quot.sound`. The included `verification.txt` records the successful check and the SHA-256 digest of the source.

## Read the public statements first

All names below are in the namespace `OrdinalVote`. The last three theorems give the voting and graph results.

| Theorem | Guarantee |
| --- | --- |
| `no_bad` | No finite mixture with mean benchmark cost one makes every candidate cost at least 7/4 in expectation. |
| `weighted_lottery` | Given voter weights, favorite sites and ordinal rows, a single lottery competes with every candidate under every compatible pseudometric. |
| `zero_decisive` | Each ordinal profile admits a lottery with expected social cost at most 7/4 of optimum for every compatible 0-decisive election. |
| `peer_selection` | For one voter per site, the expected total distance to the selected site has the same guarantee. |
| `metric_min_cut` | Isolating the selected vertex has expected crossing weight at most 7/4 of the weight of every nontrivial cut. |

In `zero_decisive` the key order of quantifiers is `(rank …) → ∃ p, ∀ d, … ∀ z, …`. The lottery depends on the reported rankings alone. The comparison is simultaneous for every hidden distance function and every benchmark candidate, including one that minimizes cost. The cost inequality is meaningful even at zero optimum.

The voter type `I` and candidate type `C` are finite, nonempty and separate. The distance function on their disjoint union may assign distance zero to distinct points. Each voter has at least one candidate at distance zero. Rank consistency then forces every top-ranked candidate to have distance zero. Smaller rank numbers mean closer candidates. Equal reported ranks require equal distances. Arbitrarily breaking distance ties into distinct ranks is allowed. A candidate can have no first-place votes.

## Proof guide

1. `Mean` encodes a probability distribution by nonnegative weights summing to one. Keeping each voter as a row makes repeated favorites harmless. The symmetry argument in `Bad.reverse2` exchanges two voter indices and uses their favorite sites. It never needs a row for an unsupported candidate.
2. `area_step`, `chord_strict`, `row_area` and `row_split` replace the paper's integral with finite inequalities. The potential uses a rational lower estimate up to 3/4 and a quadratic continuation above it. Its increments are bounded by the left rectangles, so induction on the rank suffices.
3. `Bad.reference` bounds the reference column. `Bad.forward` and the reverse estimates transfer this information to other columns. `finish` compares the reference and average bounds to give a contradiction, yielding `no_bad`.
4. `minimax` first minimizes the sum of squared positive losses for finitely many scenarios. Compactness of the lottery simplex then gives a single lottery for all scenarios. The proof normalizes a whole mixture by its mean benchmark cost and treats zero mean separately. This avoids pruning or enumerating extreme points.
5. `zero_decisive` identifies each voter's distances with those of a top-ranked candidate. `singleton_le_cut` supplies the metric reduction used by `metric_min_cut`.

## Scope

The formal result covers existence of a ranking-dependent real probability distribution with the stated distortion. The paper's polynomial-time linear program, bit-complexity bounds, finite-coin sampling procedure and optional strengthened results are outside the formalization. The proof uses classical choice and does not provide an executable voting algorithm.
