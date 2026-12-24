/* Streams the witnesses of the paper through Neumaier's loop in the binary64
 * arithmetic of this machine and compares every prefix with the exact sum.
 *
 * cc -std=gnu99 -O2 -ffp-contract=off replay.c -o replay -lm
 * usage: replay SPAN SIGN      SIGN: 0 = signed witness, 1 = nonnegative
 *
 * Needs a compiler with __int128 (GCC or Clang on a 64-bit machine) and
 * doubles evaluated in double precision (not x87).
 */
#include <float.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>

typedef long long I;

int main(int argc, char **argv)
{
    if (argc != 3 || FLT_EVAL_METHOD != 0)
        return 2;
    const int p = 53, D = atoi(argv[1]), nonneg = atoi(argv[2]);
    const int r = p - D;
    if (D < 0 || r < 7)
        return 2;
    const I P = 1LL << r, H = 1LL << (r + 1) / 2, N = 2 * H;
    const I a = (H * H - 1) / 3 % H, m = P / H + 2 * H / 3;
    const int upper = nonneg || 2 * a < H;
    const I last = nonneg || 2 * a < H ? m + 2 : m + 1;
    const I eta = upper && D == 0;
    const double U = 0x1p-52, F = ldexp(1.0, -D), t = F * U, B = N * U;
    const double scale = ldexp(1.0, 52 + D);

    volatile double s = 0, c = 0, y = 0;
    double level = 0, right = 0;
    __int128 exact = 0;
    I low = 0, wrong = 0, first = 0;

    for (I i = 1; i <= last; i++) {
        double x;
        if (i < last) {
            double next;
            if (upper || i <= H)
                next = 2.0 * (double)i - 2 * B;
            else if (i < last - 1)
                next = (double)N + (i % 2 ? 1.5 : 2 + F);
            else
                next = (double)N + 2 * B + F;
            I w = i == 1 ? 0 : 1LL << (63 - __builtin_clzll((unsigned long long)(i - 1)));
            I v = w - (i == last - 1 ? eta : 0);
            x = next - level - (double)v * U;
            level = next;
            low += v;
        } else {
            I T = P + (upper ? H : H / 2);
            double step = nonneg ? F + B : -F;
            double q = level + step, z = q - (double)T * U; /* rounded tie */
            double below = (q - z) - (double)T * U;         /* > 0: z rounds down */
            x = step - (double)(T - low) * U + (below > 0 ? t : -t);
        }
        if (fabs(x) < F || fabs(x) >= 2 || (nonneg && x < 0))
            return 3;

        volatile double old = s, sum = old + x, d, e;
        if (fabs(old) >= fabs(x)) {
            d = old - sum;
            e = d + x;
        } else {
            d = x - sum;
            e = d + old;
        }
        s = sum;
        c = c + e;
        y = s + c;

        exact += (__int128)(x * scale);
        right = ldexp((double)exact, -52 - D); /* one correct rounding */
        if (y != right) {
            wrong++;
            if (!first)
                first = i;
        }
    }
    printf("D=%-2d %s n=%lld  first wrong prefix %lld, wrong prefixes %lld\n"
           "     computed %a  correct %a\n",
           D, nonneg ? "nonneg" : "signed", last, first, wrong, y, right);
    return !(wrong == 1 && first == last);
}
