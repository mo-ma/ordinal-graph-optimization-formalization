# Ordinal Graph Optimization

Lean proofs accompanying *Ordinal Graph Optimization: Minimum Spanning Trees, Minimum Cuts, and Maximum Cuts* by Mohammad Hajiaghayi and Mohammad Mahdavi.

Each problem has its own Lake project. Start in the directory for the result you want to check. Each project pins its Lean and mathlib versions, so the three projects can be checked independently.

| Problem | Main guarantee | First file to read | Lean |
| --- | --- | --- | --- |
| [Minimum spanning tree](mst/) | Distortion at most $5.63255$ for every legal Kruskal scan | [Statements.lean](mst/Statements.lean) | 4.24.0 |
| [Minimum cut](min-cut/) | Randomized distortion at most $7/4$ for zero-decisive voting, peer selection and Minimum Cut | [OrdinalVoting.lean](min-cut/OrdinalVoting.lean) | 4.19.0 |
| [Maximum cut](max-cut/) | Expected value at least $42/65$ of optimum, giving distortion at most $65/42$ | [VerifiedMaxCut.lean](max-cut/VerifiedMaxCut.lean) | 4.19.0 |

## Running the proofs

Install Git and [elan](https://github.com/leanprover/elan). The Max-Cut replay also needs Python 3.10 or newer. The first run downloads dependencies. Start each command block at the repository root.

### Minimum spanning tree

```sh
cd mst
lake exe cache get
lake build
lake env lean Audit.lean
```

The [MST guide](mst/README.md) maps the main statements to their proofs. The project covers general metrics, the geometric factor of three, and the $118/55$ lower bound for fixed priorities. The fixed-priority proof uses a variant of the five-arm construction. The randomized MST and Steiner results are outside this development.

### Minimum cut, peer selection and voting

```sh
cd min-cut
lake exe cache get
lake env lean -DwarningAsError=true OrdinalVoting.lean
```

Look for `OrdinalVote.zero_decisive`, `OrdinalVote.peer_selection` and `OrdinalVote.metric_min_cut`. They prove the existence of a single lottery for all compatible metrics. The [Min-Cut guide](min-cut/README.md) explains the proof structure and the distinction between the lottery and its polynomial-time implementation.

### Maximum cut

```sh
cd max-cut
lake exe cache get
lake env python replay.py --jobs 4
```

Reduce the job count on machines with limited memory. The [Max-Cut guide](max-cut/README.md) describes the finite certificate, its data format and the exact replay. All witness data are included under [max-cut/data](max-cut/data/). There is no need to reproduce the search for the witnesses.

The theorem `OrdinalMaxCut.maxcut65` includes the proof of the eight-block comparison, `OrdinalMaxCut.Blocks.certificate65`. The project also proves sharpness for this rule and the universal $3/2$ lower bound on the line. The expected number of rankings read is analyzed in the paper.

## Verification scope

The MST audit and voting axiom reports check dependencies against `propext`, `Classical.choice` and `Quot.sound`. The Max-Cut checker soundness proof and lower bounds have the same dependencies. The Max-Cut upper bound additionally uses `Lean.ofReduceBool` because the 18 interval checks run via `native_decide`, which trusts the Lean compiler and runtime. The proofs do not certify running times.
