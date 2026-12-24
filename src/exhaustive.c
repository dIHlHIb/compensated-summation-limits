/* First failing length of Neumaier's loop by exhaustion, small precision.
 *
 * For every reachable state (s, c) keep the smallest and the largest exact
 * total.  The update of the state ignores the total and rounding is monotone,
 * so testing these two totals decides correctness for all of them.
 * Units: the smallest input quantum.  Independent of limits.py.
 *
 * cc -std=c99 -O2 exhaustive.c -o exhaustive
 * usage: exhaustive P D SIGN [EXPECTED]
 * SIGN: 0 = any signs, 1 = nonnegative only; the exit status is 1 if the
 * result differs from EXPECTED
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

typedef int64_t I;
typedef struct { I s, c, lo, hi; int used; } State;

enum { BITS = 20, SIZE = 1 << BITS };
static int p;

static I rn(I z)
{
    I a = z < 0 ? -z : z, q, rest, half;
    int k = 0;
    while (a >> k >= (I)1 << p)
        k++;
    if (!k)
        return z;
    q = a >> k;
    rest = a - (q << k);
    half = (I)1 << (k - 1);
    if (rest > half || (rest == half && (q & 1)))
        q++;
    return z < 0 ? -(q << k) : q << k;
}

static State *find(State *t, I s, I c)
{
    uint64_t h = ((uint64_t)s * 0x9E3779B97F4A7C15u) ^ ((uint64_t)c * 0xC2B2AE3D27D4EB4Fu);
    size_t i = (size_t)(h >> (64 - BITS));
    while (t[i].used && (t[i].s != s || t[i].c != c))
        i = (i + 1) & (SIZE - 1);
    return &t[i];
}

int main(int argc, char **argv)
{
    if (argc != 4 && argc != 5)
        return 2;
    p = atoi(argv[1]);
    int D = atoi(argv[2]), nonneg = atoi(argv[3]);
    if (p < 2 || p > 8 || D < 0 || D > p + 1)
        return 2;
    State *cur = calloc(SIZE, sizeof *cur), *next = calloc(SIZE, sizeof *next);
    if (!cur || !next)
        return 2;
    State *root = find(cur, 0, 0);
    root->used = 1;
    for (int n = 1; n < 100; n++) {
        size_t count = 0;
        for (size_t i = 0; i < SIZE; i++)
            next[i].used = 0;
        for (size_t i = 0; i < SIZE; i++) {
            if (!cur[i].used)
                continue;
            for (int g = 0; g < (nonneg ? 1 : 2); g++)
                for (int j = 0; j <= D; j++)
                    for (I M = (I)1 << (p - 1); M < (I)1 << p; M++) {
                        I x = g ? -(M << j) : M << j;
                        I a = cur[i].s, b = x;
                        if ((a < 0 ? -a : a) < (b < 0 ? -b : b)) {
                            a = x;
                            b = cur[i].s;
                        }
                        I s = rn(a + b), e = rn(rn(a - s) + b);
                        I c = rn(cur[i].c + e), y = rn(s + c);
                        I lo = cur[i].lo + x, hi = cur[i].hi + x;
                        if (rn(lo) != y || rn(hi) != y) {
                            printf("p=%d D=%d %s first failure %d\n", p, D,
                                   nonneg ? "nonnegative" : "any signs  ", n);
                            return argc == 5 && n != atoi(argv[4]);
                        }
                        if (!nonneg && s < 0)
                            continue; /* mirror image of a stored state */
                        State *q = find(next, s, c);
                        if (!q->used) {
                            if (++count > SIZE / 2)
                                return 3;
                            *q = (State){s, c, lo, hi, 1};
                        } else {
                            if (lo < q->lo) q->lo = lo;
                            if (hi > q->hi) q->hi = hi;
                        }
                    }
        }
        State *swap = cur;
        cur = next;
        next = swap;
    }
    return 3;
}
