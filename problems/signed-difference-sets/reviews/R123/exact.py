"""Independent exact solver for the finite (dim <= 2) part of the classification.
Linear system rebuilt from forms.npy with the refuter's lambda formula (octic.lambdas, brute-force validated);
integer points on X^2+4Y^2 = q = A^2+2B^2 found by resultant (interpolated Sylvester determinant) + Sturm-sequence
integer root isolation (exact Fractions), not by the target's dim2.py."""
import json, itertools
from fractions import Fraction as F
import numpy as np
from octic import canon, s as pstr, is_prime, hits

forms = np.load("../signed-lehmer/forms.npy")   # [case, i, j, (q, X, Y, A, B, 1)]
U = ["q", "X", "Y", "A", "B"]

def lam_rows(e, c):
    h = 4 * (c >> 1)
    L = []
    for m in range(8):
        v = np.zeros(6, dtype=np.int64)
        for i in range(8):
            for j in range(8):
                v += e[i] * e[j] * forms[c, (j - m) % 8, (i - m) % 8]
        v[5] += 64 * e[8] * (e[m] + e[(m + h) % 8])
        L.append(v)
    return [[F(int(x)) for x in (L[m] - L[0])] for m in range(1, 8)]

def rref(rows):
    piv, r = [], 0
    for col in range(5):
        k = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if k is None: continue
        rows[r], rows[k] = rows[k], rows[r]
        rows[r] = [x / rows[r][col] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                rows[i] = [a - rows[i][col] * b for a, b in zip(rows[i], rows[r])]
        piv.append(col); r += 1
    incons = any(all(x == 0 for x in row[:5]) and row[5] != 0 for row in rows[r:])
    return rows[:r], piv, incons

def point(rows, piv, free, vals):
    v = [F(0)] * 5
    for fc, x in zip(free, vals): v[fc] = F(x)
    for row, c in zip(rows, piv):
        v[c] = -row[5] - sum(row[fc] * v[fc] for fc in free)
    return v

def quads(v):
    q, X, Y, A, B = v
    return X * X + 4 * Y * Y - q, A * A + 2 * B * B - q

# --- univariate polys: lists of Fractions, low degree first
def trim(p):
    p = list(p)
    while p and p[-1] == 0: p.pop()
    return p
def ev(p, x): 
    r = F(0)
    for c in reversed(p): r = r * x + c
    return r
def deriv(p): return trim([i * p[i] for i in range(1, len(p))])
def prem(a, b):
    a = trim(a); b = trim(b)
    while len(a) >= len(b) and a:
        k = len(a) - len(b); c = a[-1] / b[-1]
        a = trim([a[i] - (c * b[i - k] if i >= k else 0) for i in range(len(a))])
    return a
def interp(xs, ys):
    n = len(xs); coef = [F(0)] * n
    for i in range(n):
        basis = [F(1)]; den = F(1)
        for j in range(n):
            if j == i: continue
            basis = [F(0)] + basis
            for k in range(len(basis) - 1): basis[k] -= xs[j] * basis[k + 1]
            den *= xs[i] - xs[j]
        for k in range(n): coef[k] += ys[i] * basis[k] / den
    return trim(coef)
def quad_coeffs(fn):  # fn(t) quadratic: coefficients from 3 samples
    a, b, c = fn(0), fn(1), fn(-1)
    return [a, (b - c) / 2, (b + c) / 2 - a]
def det(M):
    M = [r[:] for r in M]; n = len(M); d = F(1)
    for i in range(n):
        k = next((r for r in range(i, n) if M[r][i] != 0), None)
        if k is None: return F(0)
        if k != i: M[i], M[k] = M[k], M[i]; d = -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            M[r] = [a - f * b for a, b in zip(M[r], M[i])]
    return d
def sylv(f, g):  # formal degree 2 each
    a2, a1, a0 = f[2], f[1], f[0]; b2, b1, b0 = g[2], g[1], g[0]
    return det([[a2, a1, a0, 0], [0, a2, a1, a0], [b2, b1, b0, 0], [0, b2, b1, b0]])
def int_roots(p):
    p = trim(p)
    if not p: return None
    if len(p) == 1: return []
    seq = [p, deriv(p)]
    while trim(seq[-1]) and len(seq[-1]) > 1:
        r = prem(seq[-2], seq[-1]); 
        if not r: break
        seq.append([-c for c in r])
    def V(x):
        sg = [ev(q, x) for q in seq]; sg = [v for v in sg if v != 0]
        return sum(1 for a, b in zip(sg, sg[1:]) if (a > 0) != (b > 0))
    M = int(1 + max(abs(c / p[-1]) for c in p[:-1])) + 1
    out = []
    def rec(lo, hi):  # roots in (lo, hi]
        if V(lo) - V(hi) == 0: return
        if hi - lo <= 2:
            out.extend(n for n in range(lo + 1, hi + 1) if ev(p, n) == 0); return
        mid = (lo + hi) // 2; rec(lo, mid); rec(mid, hi)
    rec(-M, M)
    return out

def solve_case(e, c):
    rows, piv, incons = rref(lam_rows(e, c))
    if incons: return "incons", []
    free = [k for k in range(5) if k not in piv]; dim = len(free)
    pts = []
    if dim == 0:
        v = point(rows, piv, free, [])
        if quads(v) == (0, 0): pts.append(v)
    elif dim == 1:
        f = quad_coeffs(lambda t: quads(point(rows, piv, free, [t]))[0])
        g = quad_coeffs(lambda t: quads(point(rows, piv, free, [t]))[1])
        rf, rg = int_roots(f), int_roots(g)
        if rf is None and rg is None: return "curve", []
        cand = rg if rf is None else rf
        pts += [point(rows, piv, free, [t]) for t in cand if quads(point(rows, piv, free, [t])) == (0, 0)]
    elif dim == 2:
        def fg(sv):
            f = quad_coeffs(lambda t: quads(point(rows, piv, free, [sv, t]))[0])
            g = quad_coeffs(lambda t: quads(point(rows, piv, free, [sv, t]))[1])
            return f, g
        xs = [F(k) for k in range(-6, 7)]
        R = interp(xs, [sylv(*fg(x)) for x in xs])
        assert all(sylv(*fg(F(x))) == ev(R, x) for x in (17, -23, 101))  # degree <= 8 check
        if not R: return "curve", []
        for sv in int_roots(R):
            f, g = fg(F(sv))
            rf, rg = int_roots(f), int_roots(g)
            if rf is None and rg is None: return "curve", []
            cand = rg if rf is None else rf
            pts += [point(rows, piv, free, [sv, t]) for t in cand if quads(point(rows, piv, free, [sv, t])) == (0, 0)]
    else:
        return "curve", []
    return dim, [tuple(int(x) for x in v) for v in pts if all(x.denominator == 1 for x in v)]

def main():
    reps = {}
    for e in itertools.product((-1, 0, 1), repeat=9):
        if any(e): reps.setdefault(canon(e), e)
    print("classes", len(reps))
    stats, curves, primes = {}, [], {}
    for pat, e in sorted(reps.items()):
        for c in range(4):
            dim, pts = solve_case(e, c)
            stats[dim] = stats.get(dim, 0) + 1
            if dim == "curve": curves.append([pat, c]); continue
            for (q, X, Y, A, B) in pts:
                if q > 1 and is_prime(q) and q % 8 == 1:
                    f = (q - 1) // 8
                    actual = 2 * (f % 2) + (0 if pow(2, (q - 1) // 4, q) == 1 else 1)
                    norm = X % 4 == 3 and A % 4 == 3
                    if actual == c and norm:
                        primes.setdefault(q, set()).add(pat)
    print("stats", stats)
    tc = json.load(open("../signed-lehmer/curves.json"))
    print("curve cases", len(curves), "classes", len({p for p, _ in curves}),
          "same as target curves.json:", sorted(map(tuple, curves)) == sorted(map(tuple, tc)))
    for q in sorted(primes):
        h = hits(q)[0] if q < 5 * 10**7 else None
        print("prime point", q, sorted(primes[q]), "direct hits:", h)

main()
