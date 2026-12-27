# Partial Lean proof

"PROVED" refers to Lean 4.19.0. Nothing that is only assumed in Lean is called proved.

Notation of the paper: p is the precision, D+1 the number of binades, r = max(0, p−D), P = 2^r, H = 2^⌈r/2⌉.

| Claim of the note | Lean coverage |
|---|---|
| Theorem 1 for r = 0 (D ≥ p), every p ≥ 7: correct for all inputs exactly when n ≤ K = 2, for the last output and for all prefixes | **PROVED in full** by [`Limits.sharp_r0`](lean/ZeroSpanIndex.lean). |
| Theorem 1 for r ≥ 1, safety through K | **PROVED in full** by [Limits.allSafe](lean/AllSafe.lean), extending the earlier `Limits.safe_two`. |
| Theorem 1 for r ≥ 1, failure above K | **PROVED in full** by [Limits.sharp](lean/Long.lean), with the original p = 7 and r = 1 to 6 checks at every length above K by [`Limits.short7`](lean/Limits.lean). |
| Theorem 2, nonnegative inputs | **NOT covered**. |
| The nonnegative limit K₊ is K or K+1 for r ≥ 6 | **PROVED in full** as arithmetic of the two formulas, by `Limits.compare_limits`. It does not say that the formulas are the true limits. |
| Theorem 3, second-order compensation, any signs | **PROVED in full** by `sharp` for both final orders. Includes the earlier r = 0 proof `sharp_r0` and p = 7 failures `short7`. |
| Theorem 3, nonnegative inputs | **NOT covered**. |
| Sharpness of the bound for the exact pair (s, c) | **NOT covered**. |
| The numbers for bfloat16, binary16, binary32 and binary64, exhaustive searches for p ≤ 6, machine runs | The general signed formula covers those precisions. Individual entries, small-precision searches and machine runs are **not separately checked**. `#eval` evaluates K at p = 53. |

The unchanged paper says the proofs are not machine-checked. This has
been superseded for Theorem 1 and the signed part of Theorem 3 in the
integer model. See the [module guide](lean/README.md) for the change
to the long witnesses. In particular `exactThrough` proves exactness of
the pair within its residual budget, without proving the separate
optimality claim about the pair.

## Reading the main statement

[Limits.lean](lean/Limits.lean) uses mathematical integers that count ticks of size t = 2^(1−p−D), with E = 0. An `input` is a word of
precision p that is zero or has 2^(p−1) ≤ |x| < 2^(p+D) ticks, which is 2^−D ≤ |x| < 2. Signs and order are free. The factor 2^E is
removed by hand. There is no upper or lower end of the exponent range.

`step` orders the running sum and the input by magnitude, keeping the sum first when they are equal, and performs the rounded operations
s = RN(a+b), e = RN(RN(a−s)+b), c' = RN(c+e). The register d takes the exact residual of c+e, as TwoSum
would return it. The correctness of a TwoSum program is assumed by this definition. `first`, `lowFirst` and `highFirst` are the outputs
RN(s+c), RN(s+RN(c+d)) and RN(RN(s+c)+d).

`safe p D n o` says that output o is RN of the exact sum for every admissible list of length n. `safePrefixes` says it for
every prefix of every such list. `sharp_r0` proves, for p ≥ 7 and D ≥ p, that each of the two holds exactly when n ≤ K p D, where K p D = 2.
The failing input U/2+t, 3U/2, 2−U is the one of the paper, padded with zeros in front and scaled for D > p. In all failing
inputs s, c and d together still hold the exact sum, so the error comes from the last roundings.

[Binary.lean](lean/Binary.lean) rounds an integer number of ticks. `lg` is the binary logarithm of the magnitude,
`shift` the number of bits beyond p, and the spacing is 2 to that power, or one tick when nothing is discarded.
Floor division gives the two neighbouring multiples, also for negative numbers. The nearer one is taken,
and at a midpoint the tie rule decides. The rule `even` takes the neighbour with even index. A `Word` is a number that
rounding leaves unchanged, so it includes zero. A finer tick by a power of two gives the same rounded value (`rn_scale`).
Exponents are unbounded.

## Checking

`sh check.sh` needs only Lean 4.19.0 and its bundled library. It scans the sources, builds a fresh copy in a
temporary directory, prints the axiom reports and removes its files. The only axioms are `propext`,
`Classical.choice` and `Quot.sound`. No theorem uses `Lean.ofReduceBool` or `native_decide`: finite cases are
evaluated by the kernel. The `#eval` lines are diagnostics and prove nothing. The Lean sources and the shell script are
MIT licensed. This guide is CC BY 4.0.

Author dIHlHIb. Extensive AI assistance. No human expert or journal review.
