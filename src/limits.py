"""How many terms can Neumaier's compensated sum take before it can be wrong?

Radix 2, precision p (leading bit included), every operation rounded to nearest
with ties to even.  Inputs are zeros or normal numbers with
2**(E-D) <= |x| < 2**(E+1), that is, D+1 consecutive binades.  "Wrong" means that
the output differs from the exact sum rounded once.

All computations here use Python integers in units of the smallest input
quantum t = 2**(E-D-p+1), so they are exact.
"""
import sys

# First failing length for p = 2..6 (row p, column D = 0..p), by exhaustion.
SMALL = {2: (6, 4, 3), 3: (7, 5, 4, 3), 4: (9, 6, 5, 4, 3),
         5: (11, 8, 6, 5, 4, 3), 6: (14, 10, 8, 6, 5, 4, 3)}


def parameters(r):
    """P, H, a, m of the paper for r = p - D >= 3."""
    P, H = 1 << r, 1 << (r + 1) // 2
    return P, H, (H * H - 1) // 3 % H, P // H + 2 * H // 3


def first_failure(p, D, nonnegative=False):
    """Smallest n for which some admissible x_1..x_n gives a wrong output."""
    if p < 2 or D < 0:
        raise ValueError("need p >= 2 and D >= 0")
    if p < 7:
        if nonnegative:
            raise ValueError("nonnegative case: need p >= 7")
        return SMALL[p][min(D, p)]
    r = max(p - D, 0)
    if nonnegative and r < 6:
        raise ValueError("nonnegative case: need p - D >= 6")
    if r < 3:
        return r + 3
    P, H, a, m = parameters(r)
    return m + 2 if nonnegative or 2 * a < H else m + 1


def rn(z, p):
    """Round an integer to p significant bits, ties to even."""
    a = abs(z)
    k = a.bit_length() - p
    if k <= 0:
        return z
    q, rest = a >> k, a & ((1 << k) - 1)
    half = 1 << (k - 1)
    if rest > half or (rest == half and q & 1):
        q += 1
    return (q << k) if z > 0 else -(q << k)


def outputs(xs, p):
    """Yield (exact prefix sum, first order, second order s+(c+d), (s+c)+d)."""
    s = c = 0                       # Neumaier
    c2 = d = 0                      # second-order correction (Klein)
    total = 0
    for x in xs:
        total += x
        a, b = (s, x) if abs(s) >= abs(x) else (x, s)
        s = rn(a + b, p)
        e = rn(rn(a - s, p) + b, p)
        assert e == a + b - s       # the residual is exact
        c = rn(c + e, p)
        t = rn(c2 + e, p)
        d = rn(d + (c2 + e - t), p)
        c2 = t
        yield (total, rn(s + c, p), rn(s + rn(c2 + d, p), p),
               rn(rn(s + c2, p) + d, p))


def witness(p, D, nonnegative=False):
    """Yield an admissible input of length first_failure whose output is wrong."""
    if p < 7:
        raise ValueError("explicit witnesses are for p >= 7")
    r = max(p - D, 0)
    n = first_failure(p, D, nonnegative)
    D = p - r                       # a witness for D = p serves all D > p
    U = 1 << D                      # 2**(1-p) in units of t
    F = 1 << (p - 1)                # 2**-D
    one = F << D
    if r <= 6 and not nonnegative:
        yield from _short(r, U, one)
        return
    P, H, a, m = parameters(r)
    N, B = 2 * H, 2 * H * U
    upper = nonnegative or 2 * a < H
    eta = int(upper and D == 0)
    level = low = 0
    for i in range(1, n):
        if upper or i <= H:
            new = 2 * i * one - 2 * B
        elif i < n - 1:
            new = N * one + (3 * one // 2 if i % 2 else 2 * one + F)
        else:
            new = N * one + 2 * B + F
        w = 0 if i == 1 else 1 << ((i - 1).bit_length() - 1)
        v = w - (eta if i == n - 1 else 0)
        yield new - level - v * U
        level, low = new, low + v
    T = P + (H if upper else H // 2)
    step = F + B if nonnegative else -F
    z = level + step - T * U        # a tie of the last rounding
    yield step - (T - low) * U + (1 if rn(z, p) < z else -1)


def _short(r, U, one):
    if r == 0:
        yield from (U // 2 + 1, 3 * U // 2, 2 * one - U)
    elif r == 1:
        yield from (U + 1, 4 * U, 2 * one - U, 2 * one - 2 * U)
    elif r == 2:
        yield from (one, one + 7 * U, 2 * one - 2 * U, 2 * U + 1, -14 * U)
    elif r == 3:
        yield from (2 * one - 16 * U, 2 * one - U, 2 * one - 2 * U,
                    2 * one - 2 * U, one + 12 * U, 5 * U - 1)
    else:
        k, b = (7, 16) if r == 4 else (8, 32)
        yield 2 * one - b * U
        for w in (1, 2, 2, 4, 4, 4, 4)[:k - 1]:
            yield 2 * one - w * U
        if r == 4:
            yield -11 * U + 1
        elif r == 5:
            yield from (56 * U, -23 * U - 1)
        else:
            g = (16 * one - 32 * U, 35 * one // 2, 18 * one + 32 * U,
                 35 * one // 2, 18 * one + 32 * U, 16 * one + 64 * U)
            for old, new in zip(g, g[1:]):
                yield new - old - 8 * U
            yield -39 * U - 1


def doubles(D, nonnegative=False):
    """The binary64 witness for exponent span D <= 53, with E = 0, as floats."""
    from math import ldexp
    return [ldexp(x, -52 - D) for x in witness(53, D, nonnegative)]


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: python3 limits.py PRECISION EXPONENT_SPAN")
    p, D = map(int, sys.argv[1:])
    print("any signs:   correct through n = %d, can fail at n = %d"
          % (first_failure(p, D) - 1, first_failure(p, D)))
    if p >= 7 and p - D >= 6:
        k = first_failure(p, D, True)
        print("nonnegative: correct through n = %d, can fail at n = %d"
              % (k - 1, k))
