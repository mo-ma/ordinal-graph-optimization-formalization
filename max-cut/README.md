# Ordinal Max-Cut with distortion 65/42

The main result is `OrdinalMaxCut.maxcut65` in [VerifiedMaxCut.lean](VerifiedMaxCut.lean). It proves that the expected output weight is at least 42/65 times the weight of **every** comparator cut on every compatible finite pseudometric. Choosing an optimal comparator gives the distortion claim. The theorem includes replacement of constant assignments by a singleton. For strict line metrics, `proper_sharp` proves that this particular rule cannot achieve a smaller factor. The universal randomized lower bound is `maxcut_lower`, with factor 3/2.

The eight-block comparison is proved in `OrdinalMaxCut.Blocks.certificate65`. No polynomial inequality is assumed in the main theorem.

## Reproduce

Use Lean 4.19.0 and the pinned mathlib revision. With elan, Lake and Python 3.10 or later, run these commands in the directory containing this file.

```sh
lake exe cache get
lake env python replay.py --jobs 4
```

If the corresponding mathlib is already available, the second command suffices. The included run used a prepopulated mathlib environment on Windows, with five concurrent interval checks. Lower the job count if memory is limited. Use a fresh checkout to start cleanly. Both the build products and the shared library are generated under `build65`. They are excluded from version control.

The script invokes Lean with warnings treated as errors. It asks Lean to generate C for `Machine65.lean` and uses the toolchain's `leanc` to build the acceleration library. No handwritten C or C++ is used. If a platform cannot load the library, pass `--interpreted` to skip it. That option still uses `native_decide`. Python only runs the tools. The proof consumes the included witness data directly. There is no need to regenerate them.

## Trust boundary

The proof of checker soundness, `Blocks.accepted65`, uses only `propext`, `Classical.choice` and `Quot.sound`. The lower-bound theorems have the same dependencies. The final upper bound also uses **`Lean.ofReduceBool`** because Lean runs 18 finite checks through `native_decide`. This trusts Lean's native evaluation, including its compiler and runtime. The result is a Lean verification with native evaluation. It is not a kernel-only replay.

The final module prints these dependencies with `#print axioms`. No custom axiom or proof placeholder supplies any inequality. The inputs are untrusted witnesses, and no external solver, stored Boolean answer or Python arithmetic test establishes their validity. The formalized output is the stationary lottery with independent rounding. The exact stopping-time implementation, expected query count, running time and any claims about previous literature are outside the theorem.

## How the proof fits together

1. [OrdinalMaxCut.lean](OrdinalMaxCut.lean) constructs the lottery from farthest-first rankings and proves the direct comparison for a smaller side of mass at most 1/128. For the other balances it reduces the problem to eight blocks formed from the two comparator sides and four rank intervals. The seven correction terms cancel under stationarity.
2. [Machine65.lean](Machine65.lean) contains executable integer arithmetic for the coefficients and the sparse conic decompositions. Its only import is Lean's standard library.
3. [Verifier65.lean](Verifier65.lean) proves that passing the checks implies the real-valued comparison throughout a closed balance interval. It covers the clipped box by simplices, proves that midpoint splits preserve coverage, and uses symmetric quartic polarization. Each leaf has 70 ordered controls. Each control is a nonnegative combination of triangle and rank inequalities, plus a coordinatewise nonnegative remainder after accounting for symmetry.
4. The 18 files from [Band00.lean](Band00.lean) through [Band17.lean](Band17.lean) specify the endpoint values of the affine correction and prove its validity on the corresponding interval. Their union runs from 1/128 through 1/2, with consecutive endpoints checked by Lean.
5. [VerifiedMaxCut.lean](VerifiedMaxCut.lean) combines these proofs and applies the result to the finite graph. The same lottery works for all metrics compatible with the input rankings. Each undirected crossing pair contributes once.

## Witness format and size

The export used here has 601 initial simplices, 19,712 leaves over the two pivot sides and 1,379,840 leaf references. Sharing repeated controls leaves 329,723 distinct conic checks. The export contains 11,165,400 nonnegative generator weights. The subdivision can differ from the earlier C++ replay because identical controls are reused during search. Lean checks coverage and each reference directly. The new checker compares integer numerators to the exact unrounded polar coefficients.

Each interval has a witness in `data/`. For intervals 16 and 17, the corresponding Lean module concatenates parts `a` and `b` without a separator. These two parts reproduce the original witness byte for byte. The replay command reads both parts directly.

Witnesses use six-bit digits, least significant first, encoded by adding 35 to each digit. The five header integers count vertices, roots, distinct controls, weights and leaf references. Then come the scaled four-coordinate vertices, control headers, sparse generator weights, leaf references and the forest. The grid denominator is 124800 times 2²². See `page65`, `readKey`, `readWeights`, `parseSplit` and `parseRoots` for the exact decoding. These text files must remain byte-for-byte intact. The included `SHA256SUMS` is for file integrity, with no role in the proof.
