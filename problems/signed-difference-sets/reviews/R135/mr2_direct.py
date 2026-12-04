# MR2 final test from the definition: P_s(t) = 2-invariant integer Y on Z_s (s = 7 mod 8 prime, <2> = squares)
# with sum 2^t and |phi(Y)| = 2^t for phi != 1, built from every x in O_K, K = Q(sqrt(-s)), of norm 4^t:
# Y(0) = (2^t + (s-1) u/2)/s, Y(j) = (2^t - u/2 + s v (j/s)/2)/s, x = (u + v sqrt(-s))/2. Then count pairs
# (Y, Z) with Y + Z constant mod r. The norm-4^t elements come from brute force when feasible, else from
# +-2^t rho^k (rho = gamma/2^c0; for s = 7 from pi^i pibar^j, class number 1).
import sys, math
from fractions import Fraction as Fr
from r135lib import *

def norm_elems(s, t):
    lim = math.isqrt(4 ** (t + 1) // s)
    if lim <= 2 * 10 ** 6:
        N = 4 ** (t + 1); out = []
        for v in range(-lim, lim + 1):
            r_ = N - s * v * v
            if r_ < 0: continue
            u = math.isqrt(r_)
            if u * u == r_ and (u - v) % 2 == 0:
                out += [(u, v), (-u, v)] if u else [(0, v)]
        return out, "brute"
    if s == 7:   # pi = (1 + sqrt(-7))/2; pi^i pibar^j as (u, v) with x = (u + v sqrt(-7))/2
        def mul(x, y):  # ((a + b w)(c + d w))/4 * ..., w = sqrt(-7)
            (a, b), (c, d) = x, y
            return ((a * c - 7 * b * d) // 2, (a * d + b * c) // 2)
        out = set()
        for i in range(2 * t + 1):
            x = (2, 0)
            for _ in range(i): x = mul(x, (1, 1))
            for _ in range(2 * t - i): x = mul(x, (1, -1))
            out.add(x); out.add((-x[0], -x[1]))
        return sorted(out), "pi powers"
    c0 = least_c(s, t)
    g = [(u, v) for (u, v) in gen_p2c(s, c0)][0]
    out = set()
    for k in range(-(t // c0), t // c0 + 1):
        # 2^t rho^k = 2^(t - |k| c0) gamma^|k| (or conj gamma)
        gg = g if k >= 0 else (g[0], -g[1])
        x = (2 * 2 ** (t - abs(k) * c0), 0)
        for _ in range(abs(k)):
            x = ((x[0] * gg[0] - s * x[1] * gg[1]) // 2, (x[0] * gg[1] + x[1] * gg[0]) // 2)
        out.add(x); out.add((-x[0], -x[1]))
    return sorted(out), f"rho powers c0={c0}"

def perfect(s, t):
    xs, how = norm_elems(s, t)
    for (u, v) in xs: assert u * u + s * v * v == 4 ** (t + 1)
    Ys = []
    for (u, v) in xs:
        vals = (Fr(2 ** t + (s - 1) * Fr(u, 2), s), Fr(2 ** t - Fr(u, 2) + s * Fr(v, 2), s), Fr(2 ** t - Fr(u, 2) - s * Fr(v, 2), s))
        if all(y.denominator == 1 for y in vals):
            Y = tuple(int(y) for y in vals)
            assert Y[0] + (s - 1) // 2 * (Y[1] + Y[2]) == 2 ** t
            Ys.append(Y)
    return xs, how, Ys

def pairs(Ys, r, const=None):
    n = 0
    for Y in Ys:
        for Z in Ys:
            c = [(y + z) % r for y, z in zip(Y, Z)]
            if c[0] == c[1] == c[2] and (const is None or c[0] == const % r): n += 1
    return n

if __name__ == "__main__":
    lowprio()
    for (t, r, s, side_r) in [(14, 5, 7, 0), (11, 83, 7, 0), (21, 241979, 4327, 0), (43, 2389, 103, 0),
                              (71, 19786451743867228549, 7, 0), (71, 179, 7, 0), (43, 11, 103, 0), (14, 5, 3511, 0),
                              (23, 11, 5743, 0), (30, 5, 20387503, 0)]:
        a = 3 * 2 ** (t - 1); w0, w1 = a - 1, a + 1
        assert (w0 if side_r == 0 else w1) % r == 0 and (w1 if side_r == 0 else w0) % s == 0
        xs, how, Ys = perfect(s, t)
        const = 2 ** t * w1 // s if side_r == 0 else -(2 ** t) * w0 // s
        print(f"t={t} r={r} s={s}: {len(xs)} norm-4^t elements ({how}), |P_s(t)| = {len(Ys)}, "
              f"pairs const mod r: {pairs(Ys, r)}, with MR2's constant: {pairs(Ys, r, const)}", flush=True)
