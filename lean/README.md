# Exact signed length limit

Run `sh check.sh` in the package root with Lean 4.19.0 on PATH or an
absolute executable path in `LEAN`. The serial build uses the bundled
library. See [STATUS](../STATUS.md) for the scale and definitions.

[Limits.sharp](Long.lean) gives both equivalences with n ≤ K p D for
any precision p ≥ 7, span D, length n and any of the three final orders.
For example, at p = 7 and D = 0 the limit is 19. The file also checks
failure at 38 for p = 9 and D = 0, in the other residue case.

## Proof guide

* Budget proves the block sum identity, a local residual bound and the
  invariant for exact accumulation of the low sum. Threshold derives
  the inequalities needed at K without assuming which way K rounds.
* Safety covers p−D ≥ 3, including the last step when the pair can be
  inexact. Small and AllSafe handle p−D = 1 and 2, including the tie
  at the change in spacing. AllSafe gives the three safety guarantees.
* Trace verifies individual transitions. Row1 through Row6 give the six
  short failures symbolically for every allowed p. Z in the rows is
  2^(p−2+D) ticks and U is 2^D ticks. ShortSharp combines these with
  padding. The earlier fixed checks and the D ≥ p proof remain in place.
* Path, Layout and Route construct arbitrarily long prefixes. In units
  of U, write N = 2^p and F = 2^(p−D−1). In the lower case the alternating
  high sums used after H are HN+N−4H and HN+N+F before the last
  preparatory sum HN+4H+F. This variant of the paper's construction
  gives admissible increments and the required grid multiples.
* Long reduces the last preparatory residual by one U when needed to
  make its accumulated coefficient even. LastTick chooses the last
  input one tick to the appropriate side of a midpoint. The rounded
  low sum discards that tick and neither final order repairs the output.
  Padding gives failure at every larger length.

The variant witnesses establish the same length theorem for the same
algorithm and admissible lists. The proof does not certify every printed
intermediate value for the paper's particular long witnesses.

Author dIHlHIb. Heavy AI assistance. No human expert or journal review.
