"""Exact checks of the statements in the paper.  Run: python3 test_limits.py"""
import math
import sys
from limits import doubles, first_failure, outputs, parameters, rn, witness


def search(p, D, nonnegative=False, cap=40):
    """First failing length by exhaustion of all reachable states.

    For each state (s, c) the smallest and largest exact totals are enough,
    because the state update ignores the total and rounding is monotone.
    """
    grid = [(M << e) for e in range(D + 1) for M in range(1 << p - 1, 1 << p)]
    if not nonnegative:
        grid += [-x for x in grid]
    states = {(0, 0): (0, 0)}
    for n in range(1, cap):
        new = {}
        for (s, c), (lo, hi) in states.items():
            for x in grid:
                s1 = rn(s + x, p)
                c1 = rn(c + s + x - s1, p)
                y = rn(s1 + c1, p)
                if rn(lo + x, p) != y or rn(hi + x, p) != y:
                    return n
                old = new.get((s1, c1), (lo + x, hi + x))
                new[s1, c1] = min(old[0], lo + x), max(old[1], hi + x)
        states = new
    raise RuntimeError("no failure found")


def check_witness(p, D, nonnegative):
    n = first_failure(p, D, nonnegative)
    F = 1 << (p - 1)
    top = F << (min(p, D) + 1)
    count = 0
    xs = []
    for x in witness(p, D, nonnegative):
        assert F <= abs(x) < top and rn(x, p) == x
        assert x > 0 or not nonnegative
        xs.append(x)
    for count, (total, *ys) in enumerate(outputs(xs, p), 1):
        right = rn(total, p)
        assert all((y == right) == (count < n) for y in ys), (p, D, count)
    assert count == n


def check_pair(p, D):
    """m+1 positive terms after which s + c is no longer the exact sum."""
    P, H, a, m = parameters(p - D)
    U, F = 1 << D, 1 << (p - 1)
    one, B = F << D, 2 * H * U
    xs = [2 * one - 2 * B]
    xs += [2 * one - (U << ((i - 1).bit_length() - 1)) for i in range(2, m + 1)]
    xs.append(F + B - (H - a) * U - 1)
    s = c = total = 0
    for i, x in enumerate(xs, 1):
        assert F <= x < 2 * one and rn(x, p) == x
        total += x
        t = rn(s + x, p)
        c = rn(c + s + x - t, p)
        s = t
        assert (s + c == total) == (i <= m)


def main():
    print("exhaustion, p = 2, 3, 4, all spans D <= p + 1")
    for p in (2, 3, 4):
        row = [search(p, D) for D in range(p + 2)]
        print("  p=%d  %s" % (p, row))
        assert row == [first_failure(p, D) for D in range(p + 2)]

    print("closed form against the block sums of the paper")
    for r in range(3, 400):
        P, H, a, m = parameters(r)
        S = (H * H - 1) // 3 + (m - H) * H
        assert S == P - H + a and H <= m and m + 2 <= 2 * H
        assert (2 * a < H) == (H % 3 == 1)
        # m = floor(2H/3 + P/H); last safe length = nearest integer to it
        near = (2 * (2 * H * H + 3 * P) + 3 * H) // (6 * H)
        assert near == first_failure(r, 0) - 1 if r >= 7 else True

    print("witnesses, exact integers, every prefix, first and second order")
    signed = positive = 0
    for p in list(range(7, 31)) + [53, 64, 113]:
        for D in range(p + 2):
            if p - D > 17:
                continue
            check_witness(p, D, False)
            signed += 1
            if p - D >= 6:
                check_witness(p, D, True)
                positive += 1
    print("  %d signed and %d nonnegative vectors" % (signed, positive))

    pairs = [(p, D) for p in range(7, 31) for D in range(p - 6) if p - D <= 17]
    for p, D in pairs:
        check_pair(p, D)
    print("the pair (s, c) loses exactness at term m + 1: %d cases" % len(pairs))

    if sys.version_info >= (3, 12) and sys.implementation.name == "cpython":
        print("built-in sum of CPython %s on floats" % sys.version.split()[0])
        for D, nonneg in ((23, False), (23, True)):
            x = doubles(D, nonneg)
            print("  n=%d  sum %s  exact rounded %s"
                  % (len(x), sum(x).hex(), math.fsum(x).hex()))
            print("  n=%d  equal: %s" % (len(x) - 1,
                                         sum(x[:-1]) == math.fsum(x[:-1])))
    print("all tests passed")


if __name__ == "__main__":
    main()
