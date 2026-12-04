# Exact-arithmetic replacement for lattice.fp_enumerate (same interface): Fincke-Pohst with rational centre, radius
# and LDL^T (fractions.Fraction), exact x-ranges, exact energy at the leaves. Basis: any integer basis of the same
# lattice is valid, so the caller's LLL (exact integer updates) may be used first; correctness does not depend on it.
import math
from fractions import Fraction as Fr
class NodeLimitX(Exception): pass
def _dot(x, y, S): return sum(a * b * s for a, b, s in zip(x, y, S))
def _isqrt_frac(u):          # floor(sqrt(u)) for Fraction u >= 0
    return math.isqrt(u.numerator // u.denominator) if u > 0 else 0
def _sqrt_exact(u):          # sqrt(u) as Fraction if u is a rational square, else None
    p, q = u.numerator, u.denominator
    a, b = math.isqrt(p), math.isqrt(q)
    return Fr(a, b) if a * a == p and b * b == q else None
def make(lll, NodeLimit):
    def exact_fp_enumerate(a0, K, S, E, node_limit=50_000_000, box=None, deadline=None):
        r = len(K)
        if r == 0:
            return [list(a0)] if _dot(a0, a0, S) == E and (box is None or all(box[0] <= x <= box[1] for x in a0)) else []
        K = lll(K, S)
        G = [[Fr(_dot(K[i], K[j], S)) for j in range(r)] for i in range(r)]
        b = [Fr(_dot(K[i], a0, S)) for i in range(r)]
        c0 = _dot(a0, a0, S)
        # solve G zc = -b exactly (Gauss-Jordan)
        M = [row[:] + [-b[i]] for i, row in enumerate(G)]
        for col in range(r):
            piv = next(i for i in range(col, r) if M[i][col] != 0)
            M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]; M[col] = [x / pv for x in M[col]]
            for i in range(r):
                if i != col and M[i][col] != 0:
                    f = M[i][col]; M[i] = [x - f * y for x, y in zip(M[i], M[col])]
        zc = [M[i][r] for i in range(r)]
        R2 = E - c0 - sum(bi * z for bi, z in zip(b, zc))
        if R2 < 0: return []
        # LDL^T in Cohen's q form: Q(z) = sum_i q_ii (z_i - zc_i + sum_{j > i} q_ij (z_j - zc_j))^2
        q = [[Fr(0)] * r for _ in range(r)]
        A = [row[:] for row in G]
        for i in range(r):
            q[i][i] = A[i][i]
            for j in range(i + 1, r): q[i][j] = A[i][j] / A[i][i]
            for k in range(i + 1, r):
                for l in range(k, r):
                    A[k][l] = A[k][l] - q[i][k] * q[i][l] * q[i][i]; A[l][k] = A[k][l]
        out = []; z = [0] * r; nodes = [0]
        lo, hi = box if box is not None else (None, None)
        def leaf():
            a = list(a0)
            for j in range(r):
                if z[j]:
                    a = [x + z[j] * y for x, y in zip(a, K[j])]
            if _dot(a, a, S) == E and (lo is None or (min(a) >= lo and max(a) <= hi)): out.append(a)
        def rec(i, rem):
            nodes[0] += 1
            if nodes[0] > node_limit: raise NodeLimit()
            c = zc[i] - sum(q[i][j] * (z[j] - zc[j]) for j in range(i + 1, r))
            u = rem / q[i][i]
            if i == 0:
                sq = _sqrt_exact(u)
                if sq is None: return
                for x in {c + sq, c - sq}:
                    if x.denominator == 1:
                        z[0] = int(x); leaf()
                z[0] = 0; return
            s0 = _isqrt_frac(u); fc = math.floor(c)
            for x in range(fc - s0 - 1, fc + s0 + 3):
                d2 = (x - c) ** 2
                if d2 <= u:
                    z[i] = x; rec(i - 1, rem - q[i][i] * d2)
            z[i] = 0
        rec(r - 1, R2)
        return out
    return exact_fp_enumerate
