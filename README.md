# How many terms can a compensated sum take before a rounded result can be wrong?

Neumaier's compensated summation (also called Kahan-Babuska or
Kahan-Babuska-Neumaier summation) keeps a running sum `s` and a separate running sum
`c` of the rounding errors, and returns `s + c`:

    for x in data:
        t = s + x
        if abs(s) >= abs(x): c += (s - t) + x
        else:                c += (x - t) + s
        s = t
    return s + c

Is the returned number the exact sum, rounded once? For a short enough input: always.
This repository gives the **exact** length up to which this holds for every input, and an
explicit input that fails at the next term.

The paper with all proofs is [`paper/paper.pdf`](paper/paper.pdf) (LaTeX source beside it).

## Statement

Radix 2, precision `p >= 7` bits, rounding to nearest even, gradual underflow. The exponent
range must leave room: `E - D >= e_min` and `E + ceil(log2 n) + 1 <= e_max`, so that nothing
overflows. The inputs are zeros or
normal numbers whose exponents lie in `D + 1` consecutive binades,
`2^(E-D) <= |x| < 2^(E+1)`, with any signs in any order. Let `r = max(0, p - D)`,
`P = 2^r`, `H = 2^ceil(r/2)`.

* **Any signs.** The output is the correctly rounded sum for every prefix of every such
  input of length `n` if and only if `n <= K`, where `K` is the integer nearest to
  `2H/3 + P/H` for `r >= 3`, and `K = r + 2` for `r = 0, 1, 2`.
* **Nonnegative inputs**, `r >= 6`: if and only if `n <= floor(2H/3 + P/H) + 1`. This is
  `K` or `K + 1`.
* **Second-order compensation** (Klein's extra accumulator) has the same limits. The failure is a
  double rounding in the last addition, not lost information.

## Numbers

| format | p | span D | any signs: safe through | nonnegative: safe through |
|---|---:|---:|---:|---:|
| bfloat16 | 8 | 0 | 27 | 27 |
| binary16 | 11 | 0 | 75 | 75 |
| binary32 | 24 | 0 | 6,827 | 6,827 |
| binary32 | 24 | 8 | 427 | 427 |
| binary64 | 53 | 0 | 156,587,349 | 156,587,350 |
| binary64 | 53 | 10 | 4,893,355 | 4,893,355 |
| binary64 | 53 | 23 | 54,613 | 54,614 |
| binary64 | 53 | 24 | 38,229 | 38,230 |
| binary64 | 53 | 40 | 149 | 150 |

At one more term there is an input with a wrong last bit. For `p = 2..6` the paper has a table
from exhaustive search. These are worst cases. They say nothing about typical data.

## What was known, what is new

Known: M. Lange and S. Oishi (*A note on Dekker's FastTwoSum algorithm*, Numerische
Mathematik 145, 2020, doi
[10.1007/s00211-020-01114-2](https://doi.org/10.1007/s00211-020-01114-2)) proved a
sufficient length for which the pair `(s, c)` is exact. For one binade in binary64 it is
156,587,349, so that the safe direction of this number is theirs. P. Kornerup,
V. Lefevre, N. Louvet and J.-M. Muller (IEEE Transactions on Computers 61(3), 2012, doi
[10.1109/TC.2011.27](https://doi.org/10.1109/TC.2011.27)) showed that summation with
rounded additions alone, without tests, cannot always be correct from three terms on when
the exponents are not restricted. The paper discusses more related work.

New, as far as we could find:

1. the limit is exact: explicit inputs fail at term `K + 1`, so 156,587,350 can fail;
2. the exact dependence on the exponent span `D`;
3. in half of the cases one more term is safe than the exactness of the pair gives;
4. the exact limit for nonnegative inputs;
5. second-order compensation fails at the same length.

## Partial Lean proof

Lean 4.19.0 checks the **exact signed-input limit for all spans**.
[Limits.sharp](lean/Long.lean) gives the threshold K for every p ≥ 7, both
for the last result and for all prefixes, for each of the three orders.
For the widest case, when the exponents may span `D >= p` binades, for every `p >= 7`, the output is
the correctly rounded sum for all inputs of length `n` if and only if `n <= 2`. This holds for the loop above and for both orders of
second-order compensation, for the last output and for every prefix. At `p = 7` Lean also checks inputs that fail at every length
above the stated limit `K`, for `D = 1` to `7`.

For `D < p`, Lean proves safety through K and failure at every longer
length. The [Lean guide](lean/README.md) describes the witnesses.
The general formula applies at the precisions of the table above, including
binary32 and binary64. The individual table entries and hardware behavior
are not separate Lean results. The limits for nonnegative
inputs are not covered either. [STATUS.md](STATUS.md) goes through the claims one by one.

    sh check.sh

builds the [sources](lean) in a temporary directory with Lean 4.19.0 and its bundled library, and prints the axioms used. Set `LEAN`
to the absolute path of the executable if it is not on PATH. The paper predates this addition.

## Reproduce

Python 3.8 or later and GCC or Clang on a 64-bit machine, no other packages. Well under a
minute:

    sh reproduce.sh

| file | what it does |
|---|---|
| `src/limits.py` | the limits and the failing inputs. `python3 src/limits.py 53 23` prints the limits for precision 53 and span 23 |
| `src/test_limits.py` | exact integer checks: exhaustion for `p = 2, 3, 4`, 458 signed and 269 nonnegative failing inputs at every prefix, first and second order; loss of exactness of the pair at term `m + 1` in 209 cases |
| `src/exhaustive.c` | separate exhaustive search, used for `p = 5, 6, 7` |
| `src/replay.c` | runs the failing inputs in the binary64 arithmetic of your machine, all 156,587,350 terms included, against an exact 128-bit sum |

A quick look in CPython 3.12 or later, whose built-in `sum` uses this loop for floats:

    cd src
    python3 -c "from limits import doubles; import math; x = doubles(23); print(len(x), sum(x).hex(), math.fsum(x).hex())"

The two results differ in the last bit. That is an illustration, not a bug: the
documentation of `sum` promises better accuracy, not correct rounding.

The paper needs only a LaTeX kernel and `amsmath`: `cd paper && pdflatex paper.tex`
(twice). The class file `note.cls` is included. The PDF here was made with a XeTeX-based
engine and other fonts, so line breaks will differ.

## Limits

* Only the loop above and its second-order version. Not Kahan's original loop, which
  feeds the correction back, and not blocked, vectorised or parallel sums.
* Radix 2, ties to even, each operation rounded once to the same precision. No extended
  registers, no reordering by the compiler.
* All nonzero inputs must lie in the stated exponent range. One smaller nonzero input is
  enough to leave the theorem.
* For nonnegative inputs with `p - D <= 5` there is no complete result.
* The proofs are on paper. Only the cases named above are also checked in Lean. The programs check finitely
  many cases.
* The literature search used web search. Some older sources, and M. Lange's 2022 paper on
  summation into buckets (doi 10.1145/3544488), could not be read in full.
  An unnoticed earlier proof of a part is possible; please open an issue if you know one.

## How this was made

The proofs, the programs and the text were produced with heavy use of AI systems.
Independent AI reviews re-derived the proofs and searched for counterexamples with their own
programs. The results on nonnegative inputs and second-order compensation came out of
those reviews and were then re-derived once more. Another AI review compared the earlier Lean statements
with the paper, rebuilt that proof and tested changed statements. An independent AI reader compared the added Lean statements with the text. **No human expert and no journal has
reviewed this work.**

## Licence

Code: MIT ([`LICENSE`](LICENSE)). Paper and text: CC BY 4.0
([`LICENSE-TEXT.md`](LICENSE-TEXT.md)).
