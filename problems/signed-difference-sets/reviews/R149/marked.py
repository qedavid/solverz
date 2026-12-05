"""R145: the sentence after Proposition marked (marked counts), recomputed.

(320, 306, 162) in Z2 x Z4 x Z40, quotient H = Z2 x Z4 x Z4 (N = 32, c = 10), p = 3, j = 1 (q = 3).
For s' = +-228 and t0 in {0, 1, 2}: the largest sum of mbar over real counts and over integer counts with the
moments N, s', Q = k + lam (c - 1), and whether weights of the two kinds of the proposition exist (LP duality).
Also: is the joint system (both inequalities of (marked)) feasible exactly when each one is?
Usage: python marked.py
"""
import math
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

v, k, lam = 320, 306, 162
N, c, q = 32, 10, 3
s = math.isqrt(k + lam * (v - 1))
assert s * s == k + lam * (v - 1)
Q = k + lam * (c - 1)
n = k - lam
print("s =", s, " n =", n, "= 9 * 16;  Q =", Q, "; 3 = -1 mod 4 (exp H = 4), 3 does not divide 32")


def mbar(x):
    return c if (c - x) % 2 == 0 else c - 1


for sp in (s, -s):
    for t0 in range(q):
        V = [x for x in range(-c, c + 1) if (x - t0) % q == 0]
        A_eq = np.array([[1] * len(V), V, [x * x for x in V]], dtype=float)
        b_eq = np.array([N, sp, Q], dtype=float)
        r = linprog([-mbar(x) for x in V], A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * len(V), method="highs")
        r2 = linprog([abs(x) for x in V], A_eq=A_eq, b_eq=b_eq, bounds=[(0, None)] * len(V), method="highs")
        if r.status != 0:
            print(f" s'={sp:5d} t0={t0}: moments infeasible over the reals (V = {V})")
            continue
        # integer counts by dynamic programming over the values
        best_hi, best_lo, cnt = None, None, 0

        @lru_cache(maxsize=None)
        def go(i, left, sm, sq):
            """(max sum mbar, min sum |x|) over integer counts of V[i:], or None."""
            if i == len(V):
                return (0, 0) if (left == 0 and sm == sp and sq == Q) else None
            x = V[i]
            best = None
            for m in range(left + 1):
                if sq + m * x * x > Q:
                    break
                r_ = go(i + 1, left - m, sm + m * x, sq + m * x * x)
                if r_ is not None:
                    cand = (r_[0] + m * mbar(x), r_[1] + m * abs(x))
                    best = cand if best is None else (max(best[0], cand[0]), min(best[1], cand[1]))
            return best

        res = go(0, N, 0, 0)
        # joint real feasibility: sum |x| <= k <= sum mbar
        A_ub = np.array([[abs(x) for x in V], [-mbar(x) for x in V]], dtype=float)
        rj = linprog([0] * len(V), A_eq=A_eq, b_eq=b_eq, A_ub=A_ub, b_ub=[k, -k], bounds=[(0, None)] * len(V),
                     method="highs")
        print(f" s'={sp:5d} t0={t0}: real max sum mbar = {-r.fun:.4f}, real min sum |x| = {r2.fun:.4f}, "
              f"joint real system feasible: {rj.status == 0}; integer counts: "
              + ("none" if res is None else f"max sum mbar = {res[0]}, min sum |x| = {res[1]}") + f"  (k = {k})")
