"""Lean certificates for I25's kills: the mod-q split on a quotient closed by lattice enumeration
(`lean/SignedDifferenceSets/QuotSplit.lean`, `Fincke.lean`).

`quotsplitrows.py plan <id>...`: per quotient problem (H, q, v, k, λ) the classes, branches and the
exact enumeration's node count (the same nodes as the kernel's `Fincke.fpGo`).
`quotsplitrows.py write <folder> <module> <id>...`: one Lean module
`lean/SignedDifferenceSets/<folder>/<module>.lean` with the rows' quotient problems and row theorems
(never overwrites).

Mirrors the kernel exactly: classes (`QuotSplit.Cls`: order m, an irreducible factor P of Φ_m mod q,
exponent coefficients, Bézout certificates for X^{m/p} − 1), rows (`rowsE`, `rowsN`), the echelon form
mod q (`rref`, unique), generators Γ (`gammaRow`), an LLL basis B of the embedded lattice
(rows (Γᵢ, W ΣΓᵢ)) with C = T⁻¹ (Γ = C B), the exact LDLᵀ in fractions, the integer levels
(`levelOf`, K = 1024) and the search (`fpGo`, `leafOf`). Untrusted: Lean rechecks everything.
Standard library and numpy (floating LLL only; every certificate number is exact).
"""
import csv
import itertools
import os
import random
import sys
from fractions import Fraction as Fr
from math import gcd, isqrt, prod
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean" / "SignedDifferenceSets"
KILLS = ROOT / "scratch" / "p17" / "kills.tsv"
K_SCALE = 1024          # `Fincke` level costs times K (K > n makes the leaf filter exact)
PACK_BITS = 20          # packed integer rows: entries in (−2^19, 2^19)
OFF = 1 << (PACK_BITS - 1)


def lcm(a, b):
    return a // gcd(a, b) * b


def prime_factors(m):
    ps, p = [], 2
    while p * p <= m:
        if m % p == 0:
            ps.append(p)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        ps.append(m)
    return ps


def mult_order(q, m):
    e, x = 1, q % m
    while x != 1:
        x = x * q % m
        e += 1
    return e


# ---------- polynomials over F_q (constant first) ----------

def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def psub(a, b, q):
    n = max(len(a), len(b))
    return ptrim([((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)) % q for i in range(n)])


def padd(a, b, q):
    n = max(len(a), len(b))
    return ptrim([((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % q for i in range(n)])


def pmul(a, b, q):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % q
    return ptrim(r)


def pdivmod(a, b, q):
    a, b = ptrim(a), ptrim(b)
    db = len(b) - 1
    if len(a) < len(b):
        return [], a
    inv = pow(b[-1], q - 2, q)
    r = list(a)
    quo = [0] * (len(r) - db)
    for i in range(len(quo) - 1, -1, -1):
        c = r[i + db] * inv % q
        quo[i] = c
        if c:
            for j in range(db + 1):
                r[i + j] = (r[i + j] - c * b[j]) % q
    return ptrim(quo), ptrim(r[:db])


def pmod(a, b, q):
    return pdivmod(a, b, q)[1]


def ppowmod(a, e, m, q):
    r, b = [1], pmod(a, m, q)
    while e:
        if e & 1:
            r = pmod(pmul(r, b, q), m, q)
        b = pmod(pmul(b, b, q), m, q)
        e >>= 1
    return pmod(r, m, q)


def pgcd(a, b, q):
    a, b = ptrim(a), ptrim(b)
    while b:
        a, b = b, pmod(a, b, q)
    if a:
        inv = pow(a[-1], q - 2, q)
        a = [x * inv % q for x in a]
    return a


def pinv(a, m, q):
    """Inverse of a mod the monic m over F_q."""
    r0, r1 = ptrim(m), pmod(a, m, q)
    t0, t1 = [], [1]
    while r1:
        quo, r = pdivmod(r0, r1, q)
        r0, r1 = r1, r
        t0, t1 = t1, psub(t0, pmul(quo, t1, q), q)
    assert len(r0) == 1, "not invertible"
    inv = pow(r0[0], q - 2, q)
    return pmod([x * inv % q for x in t0], m, q)


def is_irreducible(g, q):
    n = len(g) - 1
    x = [0, 1]
    if ppowmod(x, q ** n, g, q) != pmod(x, g, q):
        return False
    for p in prime_factors(n):
        if pgcd(g, psub(ppowmod(x, q ** (n // p), g, q), x, q), q) != [1]:
            return False
    return True


def cyclo_factor(m, q, rng):
    """A monic irreducible factor of Φ_m over F_q (constant first, leading 1)."""
    f = mult_order(q, m)
    if f == 1:
        while True:
            b = pow(rng.randrange(1, q), (q - 1) // m, q)
            if all(pow(b, m // p, q) != 1 for p in prime_factors(m)):
                return [(-b) % q, 1]
    while True:
        g = [rng.randrange(q) for _ in range(f)] + [1]
        if is_irreducible(g, q):
            break
    N = q ** f - 1
    while True:
        a = ptrim([rng.randrange(q) for _ in range(f)])
        if not a:
            continue
        b = ppowmod(a, N // m, g, q)
        if all(ppowmod(b, m // p, g, q) != [1] for p in prime_factors(m)):
            break
    conj = [b]
    for _ in range(f - 1):
        conj.append(ppowmod(conj[-1], q, g, q))
    poly = [[1]]
    for cj in conj:
        neg = pmod([(-x) % q for x in cj], g, q)
        new = [[] for _ in range(len(poly) + 1)]
        for i, co in enumerate(poly):
            new[i + 1] = padd(new[i + 1], co, q)
            new[i] = padd(new[i], pmod(pmul(co, neg, q), g, q), q)
        poly = new
    out = []
    for co in poly:
        assert len(co) <= 1
        out.append(co[0] if co else 0)
    assert out[-1] == 1 and len(out) == f + 1
    return out


# ---------- the kernel's functions, mirrored ----------

def expo(ds, cs, i):
    """`QuotSplit.expo`: Σ_l cs_l · digit_l(i), first factor most significant."""
    tot = 0
    for d, c in zip(reversed(ds), reversed(cs)):
        tot += c * (i % d)
        i //= d
    return tot


def add_idx(ds, i, j):
    """`Indexed.addIdx` of `ZMod d₁ × ⋯` (first factor most significant)."""
    out, mul = 0, 1
    for d in reversed(ds):
        out += ((i % d + j % d) % d) * mul
        mul *= d
        i //= d
        j //= d
    return out


def mul_x(q, fl, p):
    """`ModQSplit.mulX`."""
    last = p[-1] if p else 0
    shifted = [0] + p[:-1]
    return [(a + (q - last % q) * c) % q for a, c in zip(shifted, fl)]


def tab_of(q, fl, m):
    """`QuotSplit.tabOf`: X^0, …, X^m mod P."""
    f = len(fl)
    T = [[1] + [0] * (f - 1)]
    for _ in range(m):
        T.append(mul_x(q, fl, T[-1]))
    return T


def rows_of(q, h, fl, m, e):
    T = tab_of(q, fl, m)
    cols = [T[e(i) % m] for i in range(h)]
    return [[col[r] for col in cols] for r in range(len(fl))]


def rref(q, h, rows):
    """`QuotSplit.rref` (unique: reduced echelon form, pivots ascending)."""
    done, todo = [], [list(r) for r in rows]
    for col in range(h):
        k = next((i for i, r in enumerate(todo) if r[col] % q), None)
        if k is None:
            continue
        r = todo.pop(k)
        inv = pow(r[col] % q, q - 2, q)
        p = [x * inv % q for x in r]
        el = lambda rr: [(a - rr[col] * b) % q for a, b in zip(rr, p)]
        done = [(c, el(rr)) for c, rr in done] + [(col, p)]
        todo = [el(rr) for rr in todo]
    return done


def gamma(q, h, E):
    piv = {c: r for c, r in E}
    out = []
    for i in range(h):
        if i in piv:
            out.append([q if k == i else 0 for k in range(h)])
        else:
            out.append([1 if k == i else (-piv[k][i] if k in piv else 0) for k in range(h)])
    return out


def lll(B, delta=0.99):
    """Floating LLL with exact integer rows; returns (B', Tinv) with B' = T B and Tinv = T⁻¹."""
    n = len(B)
    b = [list(map(int, r)) for r in B]
    Ti = [[int(i == j) for j in range(n)] for i in range(n)]  # T⁻¹, columns follow T's rows

    def gso():
        M = np.array(b, dtype=float)
        mu = np.zeros((n, n))
        Bn = np.zeros(n)
        Bs = np.zeros_like(M)
        for i in range(n):
            v = M[i].copy()
            for j in range(i):
                mu[i, j] = M[i] @ Bs[j] / Bn[j]
                v -= mu[i, j] * Bs[j]
            Bs[i] = v
            Bn[i] = v @ v
        return mu, Bn

    mu, Bn = gso()
    k, swaps = 1, 0
    while k < n:
        for j in range(k - 1, -1, -1):
            r = int(round(mu[k, j]))
            if r:
                b[k] = [x - r * y for x, y in zip(b[k], b[j])]
                for row in Ti:           # T row k -= r T row j  <=>  Tinv col j += r Tinv col k
                    row[j] += r * row[k]
                mu[k, :j] -= r * mu[j, :j]
                mu[k, j] -= r
        if Bn[k] >= (delta - mu[k, k - 1] ** 2) * Bn[k - 1]:
            k += 1
            continue
        b[k], b[k - 1] = b[k - 1], b[k]
        for row in Ti:
            row[k], row[k - 1] = row[k - 1], row[k]
        swaps += 1
        if swaps % 64 == 0:
            mu, Bn = gso()
        else:
            m = mu[k, k - 1]
            Bnew = Bn[k] + m * m * Bn[k - 1]
            mu[k, k - 1] = m * Bn[k - 1] / Bnew
            Bn[k] = Bn[k - 1] * Bn[k] / Bnew
            Bn[k - 1] = Bnew
            tmp = mu[k, :k - 1].copy()
            mu[k, :k - 1] = mu[k - 1, :k - 1]
            mu[k - 1, :k - 1] = tmp
            for i in range(k + 1, n):
                t = mu[i, k]
                mu[i, k] = mu[i, k - 1] - m * t
                mu[i, k - 1] = t + mu[k, k - 1] * mu[i, k]
        k = max(k - 1, 1)
    return b, Ti


def ldl(B, W, s):
    """`Fincke.ldlRows` in fractions: rows (μ_i, D_i, c_i)."""
    n = len(B)
    sums = [sum(r) for r in B]
    G = [[Fr(sum(x * y for x, y in zip(B[i], B[j])) + W * W * sums[i] * sums[j]) for j in range(n)]
         for i in range(n)]
    u = [Fr(W * W * s * sums[i]) for i in range(n)]
    rows = []
    for i in range(n):
        mu = []
        for j in range(i):
            rj = rows[j]
            mu.append((G[i][j] - sum(mu[l] * rj[0][l] * rows[l][1] for l in range(j))) / rj[1])
        D = G[i][i] - sum(mu[l] * mu[l] * rows[l][1] for l in range(i))
        assert D > 0
        c = (u[i] - sum(mu[l] * rows[l][2] * rows[l][1] for l in range(i))) / D
        rows.append((mu, D, c))
    return rows


def levels(rows, K):
    """`Fincke.levelOf` for every level."""
    n = len(rows)
    out = []
    for l in range(n):
        col = [rows[l + 1 + t][0][l] for t in range(n - l - 1)]
        a = rows[l][2].denominator
        for m in col:
            a = lcm(a, m.denominator)
        om = rows[l][1] / (a * a)
        tail = [m * a for m in col]
        g = rows[l][2] * a
        assert all(x.denominator == 1 for x in tail) and g.denominator == 1
        out.append((a, [int(x) for x in tail], int(g), K * om.numerator, om.denominator))
    return out


class Problem:
    def __init__(self, ds, q, v, k, lam):
        self.ds, self.q, self.v, self.k, self.lam = ds, q, v, k, lam
        self.h = prod(ds)
        self.c = v // self.h
        s2 = k + lam * (v - 1)
        self.s = isqrt(s2)
        assert self.s * self.s == s2 and v % self.h == 0
        self.S = k + lam * (self.c - 1)
        self.t = lam * self.c
        self.W = isqrt(self.S) + 1
        self.add = [[add_idx(ds, i, j) for j in range(self.h)] for i in range(self.h)]

    def fails(self, y):
        """`!vecOK`."""
        h, c, k = self.h, self.c, self.k
        if len(y) != h or any(abs(a) > c for a in y) or sum(y) != self.s:
            return True
        if sum(a * a for a in y) != self.S:
            return True
        ab = sum(abs(a) for a in y)
        if ab > k or (k - ab) % 2:
            return True
        for g in range(1, h):
            if sum(y[x] * y[self.add[x][g]] for x in range(h)) != self.t:
                return True
        return False

    def classes(self, rng):
        ds, q = self.ds, self.q
        seen, cls = {}, []
        for t in itertools.product(*[range(d) for d in ds]):
            if all(x == 0 for x in t) or t in seen:
                continue
            m = 1
            for x, d in zip(t, ds):
                m = lcm(m, d // gcd(x, d))
            orb, u = [], t
            while u not in orb:
                orb.append(u)
                u = tuple(x * q % d for x, d in zip(u, ds))
            for u in orb:
                seen[u] = len(cls)
            assert all(x * m % d == 0 for x, d in zip(t, ds))
            cls.append({"m": m, "t": t, "cs": [x * m // d for x, d in zip(t, ds)], "f": len(orb)})
        Ps = {}
        for i, cl in enumerate(cls):
            neg = tuple((-x) % d for x, d in zip(cl["t"], ds))
            cl["inv"] = seen[neg]
            m = cl["m"]
            cl["j"] = 0
            if cl["inv"] == i:
                cl["j"] = next(j for j in range(cl["f"]) if (pow(q, j, m) + 1) % m == 0)
            if m not in Ps:
                Ps[m] = cyclo_factor(m, q, rng)
            P = Ps[m]
            assert len(P) - 1 == cl["f"]
            cl["fl"] = P[:-1]
            T = tab_of(q, cl["fl"], m)
            ws = []
            for p in range(2, m + 1):
                if m % p == 0:
                    A = psub(T[m // p], [1], q)
                    ws.append((p, pinv(A, P, q)))
            cl["ws"] = ws
        self.cls = cls
        self.selfs = [i for i, cl in enumerate(cls) if cl["inv"] == i]
        self.pairs = [i for i, cl in enumerate(cls) if cl["inv"] > i]
        # the class whose E side is fixed (b -> b o neg), the other self-inverse classes and pairs
        if self.pairs:
            self.first, self.rest_selfs, self.rest_pairs = self.pairs[0], self.selfs, self.pairs[1:]
        else:
            self.first, self.rest_selfs, self.rest_pairs = self.selfs[0], self.selfs[1:], []

    def rowsE(self, i):
        cl = self.cls[i]
        return rows_of(self.q, self.h, cl["fl"], cl["m"], lambda x: expo(self.ds, cl["cs"], x))

    def rowsN(self, i):
        cl = self.cls[i]
        m = cl["m"]
        return rows_of(self.q, self.h, cl["fl"], m, lambda x: m - expo(self.ds, cl["cs"], x) % m)

    def branches(self):
        """(bits, rows) for every branch; the first pair takes its E side."""
        acc0 = self.rowsE(self.first)
        for i in self.rest_selfs:
            acc0 = acc0 + self.rowsE(i)
        rest = self.rest_pairs
        sides = [(self.rowsE(i), self.rowsN(i)) for i in rest]
        for bits in range(2 ** len(rest)):
            rows = list(acc0)
            for j, (A, B) in enumerate(sides):
                rows = (B if (bits >> j) & 1 else A) + rows
            yield bits, rows

    def branch_cert(self, rows):
        q, h, W = self.q, self.h, self.W
        E = rref(q, h, rows)
        Gm = gamma(q, h, E)
        Bp = [g + [W * sum(g)] for g in Gm]
        Bred, Ti = lll(Bp)
        B = [r[:h] for r in Bred]
        C = Ti
        for i in range(h):  # Γ = C B exactly
            assert [sum(C[i][l] * B[l][kk] for l in range(h)) for kk in range(h)] == Gm[i]
        return E, B, C

    def search(self, B, cap=10 ** 9):
        """`Fincke.fpOK`'s search, node for node; returns (ok, nodes, leaves tested)."""
        n, W, s, S = len(B), self.W, self.s, self.S
        rows = ldl(B, W, s)
        lv = levels(rows, K_SCALE)
        R0 = Fr(W * W * s * s) - sum(r[1] * r[2] * r[2] for r in rows)
        v = K_SCALE * (S - R0)
        bud0 = v.numerator // v.denominator
        st = {"nodes": 0, "tests": 0}
        x = [0] * n

        def go(l, bud):
            if l < 0:
                if n <= bud:
                    return True
                st["tests"] += 1
                y = [sum(x[i] * B[i][kk] for i in range(n)) for kk in range(self.h)]
                return self.fails(y)
            a, tail, g, num, den = lv[l]
            base = sum(tail[t] * x[l + 1 + t] for t in range(len(tail))) - g
            x0 = -(base // a)
            for start, step in ((x0, 1), (x0 - 1, -1)):
                xv = start
                while True:
                    w = a * xv + base
                    cost = num * w * w // den
                    if bud < cost:
                        break
                    st["nodes"] += 1
                    if st["nodes"] > cap:
                        raise TimeoutError
                    x[l] = xv
                    if not go(l - 1, bud - cost):
                        return False
                    xv += step
            return True

        ok = go(n - 1, bud0)
        return ok, st["nodes"], st["tests"]

    # ---------- the search split over declarations (`Fincke.fpOK_of_split`) ----------

    def prep(self, B):
        """The levels and the budget, as `Fincke.fpPrep` fixes them."""
        n, W, s, S = len(B), self.W, self.s, self.S
        rows = ldl(B, W, s)
        lv = levels(rows, K_SCALE)
        R0 = Fr(W * W * s * s) - sum(r[1] * r[2] * r[2] for r in rows)
        v = K_SCALE * (S - R0)
        return lv, v.numerator // v.denominator

    def walk(self, B, lv, l, x, bud, depth, out, cap=10 ** 10):
        """`fpGo` from level `l` (x[l+1:] fixed); with `depth` > 0 stop `depth` levels down and append
        (prefix, budget) to `out` (`fpTop`). Returns (ok, nodes)."""
        n = len(B)
        st = {"nodes": 0}

        def go(l, bud, depth):
            if depth == 0:
                out.append((list(x[l + 1:]), bud))
                return True
            if l < 0:
                if n <= bud:
                    return True
                y = [sum(x[i] * B[i][kk] for i in range(n)) for kk in range(self.h)]
                return self.fails(y)
            a, tail, g, num, den = lv[l]
            base = sum(tail[t] * x[l + 1 + t] for t in range(len(tail))) - g
            x0 = -(base // a)
            for start, step in ((x0, 1), (x0 - 1, -1)):
                xv = start
                while True:
                    w = a * xv + base
                    cost = num * w * w // den
                    if bud < cost:
                        break
                    st["nodes"] += 1
                    if st["nodes"] > cap:
                        raise TimeoutError
                    x[l] = xv
                    if not go(l - 1, bud - cost, depth - 1):
                        return False
                    xv += step
            x[l] = 0
            return True

        ok = go(l, bud, depth)
        return ok, st["nodes"]

    def subtrees(self, B, lv, pre, bud, depth):
        """(nodes of `fpTop` from `pre` down `depth` levels, [(prefix, nodes below it)]) by one walk
        of the subtree below `pre` (`pre` = [x_l, …, x_{n−1}], `bud` its remaining budget)."""
        n = len(B)
        x = [0] * (n - len(pre)) + list(pre)
        out = []
        st = {"top": 0}

        def go(l, bud, d):
            if l < 0:
                if n <= bud:
                    return 0
                y = [sum(x[i] * B[i][kk] for i in range(n)) for kk in range(self.h)]
                assert self.fails(y), "a vector meets the demands"
                return 0
            a, tail, g, num, den = lv[l]
            base = sum(tail[t] * x[l + 1 + t] for t in range(len(tail))) - g
            x0 = -(base // a)
            tot = 0
            for start, step in ((x0, 1), (x0 - 1, -1)):
                xv = start
                while True:
                    w = a * xv + base
                    cost = num * w * w // den
                    if bud < cost:
                        break
                    x[l] = xv
                    if d < depth:
                        st["top"] += 1
                    sub = go(l - 1, bud - cost, d + 1)
                    if d + 1 == depth:
                        out.append((list(x[l:]), sub))
                    tot += 1 + sub
                    xv += step
            x[l] = 0
            return tot

        go(n - 1 - len(pre), bud, 0)
        return st["top"], out

    def plan(self, B, lv, pre, bud, size, cap):
        """A nested split of the search below `pre`: (depth, items) with items ("chunk", prefixes,
        nodes) or ("sub", prefix, plan)."""
        n = len(B)
        best = None
        for depth in range(1, n - len(pre) + 1):
            top, out = self.subtrees(B, lv, pre, bud, depth)
            if top > cap:
                break
            best = (depth, out)
            if max((sz for _, sz in out), default=0) <= cap:
                break
        assert best is not None, "top too big at depth 1"
        depth, out = best
        items, cur, tot = [], [], 0
        for p2, sz in out:
            if sz > cap:
                b2 = bud - sum(self.level_cost(lv, n, p2[k:]) for k in range(len(p2) - len(pre)))
                items.append(("sub", p2, self.plan(B, lv, p2, b2, sz, cap)))
                continue
            if cur and tot + sz > cap:
                items.append(("chunk", cur, tot))
                cur, tot = [], 0
            cur.append(p2)
            tot += sz + 1
        if cur:
            items.append(("chunk", cur, tot))
        return depth, items

    @staticmethod
    def level_cost(lv, n, xs):
        """The cost of the first entry of `xs` = [x_l, …] at its level (`Fincke.pathCost`'s term)."""
        v, rest = xs[0], xs[1:]
        a, tail, g, num, den = lv[n - (len(rest) + 1)]
        w = a * v + (sum(t * r for t, r in zip(tail, rest)) - g)
        return num * w * w // den

    def split(self, B, cap, max_depth=14):
        """One walk of the whole search recording the subtree size of every prefix down to
        `max_depth`; the smallest depth whose subtrees and top stay under `cap`, its prefixes in
        chunks of at most `cap` nodes. Returns (lv, bud0, depth, chunks, top nodes)."""
        n = len(B)
        lv, bud0 = self.prep(B)
        x = [0] * n
        rec = {}

        def go(l, bud, depth):
            if l < 0:
                if n <= bud:
                    return 0
                y = [sum(x[i] * B[i][kk] for i in range(n)) for kk in range(self.h)]
                assert self.fails(y), "a vector meets the demands"
                return 0
            a, tail, g, num, den = lv[l]
            base = sum(tail[t] * x[l + 1 + t] for t in range(len(tail))) - g
            x0 = -(base // a)
            tot = 0
            for start, step in ((x0, 1), (x0 - 1, -1)):
                xv = start
                while True:
                    w = a * xv + base
                    cost = num * w * w // den
                    if bud < cost:
                        break
                    x[l] = xv
                    sub = go(l - 1, bud - cost, depth + 1)
                    if depth + 1 <= max_depth:
                        rec.setdefault(depth + 1, []).append((list(x[l:]), sub))
                    tot += 1 + sub
                    xv += step
            x[l] = 0
            return tot

        go(n - 1, bud0, 0)
        for depth in range(1, min(max_depth, n - 1) + 1):
            out = rec.get(depth, [])
            top = sum(len(rec.get(d, [])) for d in range(1, depth + 1))
            if out and max(sz for _, sz in out) <= cap and top <= cap:
                chunks, cur, tot = [], [], 0
                for pre, sz in out:
                    if cur and tot + sz > cap:
                        chunks.append((cur, tot))
                        cur, tot = [], 0
                    cur.append(pre)
                    tot += sz + 1
                if cur:
                    chunks.append((cur, tot))
                return lv, bud0, depth, chunks, top
        raise ValueError("no depth")


def load_rows(ids):
    keys = {}
    for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8")):
        keys[r["id"]] = (r["key"], r["status"])
    kills = {r["id"]: r for r in csv.DictReader(open(KILLS, encoding="utf-8"), delimiter="\t")}
    out = []
    for rid in ids:
        key, status = keys[rid]
        inner = key[4:-1]
        vkl, shape = inner.split(",[")
        v, k, lam = map(int, vkl.split(","))
        gs = [int(z) for z in shape.rstrip("]").split(",")]
        kr = kills[rid]
        hs = [int(z) for z in kr["H"].strip("[]").split(",")]
        out.append(dict(id=rid, v=v, k=k, lam=lam, gs=gs, hs=hs, q=int(kr["q"]), status=status))
    return out


def plan(ids):
    rng = random.Random(25)
    for row in load_rows(ids):
        pr = Problem(row["hs"], row["q"], row["v"], row["k"], row["lam"])
        pr.classes(rng)
        tot = 0
        nb = 0
        for bits, rows in pr.branches():
            E, B, C = pr.branch_cert(rows)
            ok, nodes, tests = pr.search(B)
            assert ok, (row["id"], bits)
            tot += nodes
            nb += 1
        print(row["id"], row["hs"], "q", row["q"], "h", pr.h, "pairs", len(pr.pairs), "selfs",
              len(pr.selfs), "branches", nb, "nodes", tot, flush=True)


# ---------- Lean emission ----------

def lst(v):
    return "[" + ", ".join(str(x) for x in v) + "]"


def packed(M):
    """Rows of M packed in base 2^b with offset 2^(b-1): (base, off, packed numbers)."""
    m = max((abs(x) for r in M for x in r), default=0)
    bits = max(8, m.bit_length() + 2)
    base, off = 1 << bits, 1 << (bits - 1)
    out = []
    for r in M:
        N = 0
        for x in reversed(r):
            assert -off < x < off
            N = N * base + (x + off)
        out.append(N)
    return base, off, out


def num_lit(N):
    """A natural number literal, as `ofLimbs80 [...]` when it has more than 80 digits."""
    d = str(N)
    if len(d) <= 80:
        return d
    limbs = []
    while d:
        limbs.append(d[-80:])
        d = d[:-80]
    limbs.reverse()
    return "ofLimbs80 [" + ", ".join(str(int(x)) for x in limbs) + "]"


def packed_text(M, h):
    base, off, nums = packed(M)
    return (f"unpackRows {base} {off} {h}\n    "
            + wrap("[" + ", ".join(num_lit(N) for N in nums) + "]", 92, "  "))


def zmod_type(ds):
    return " × ".join(f"ZMod {d}" for d in ds)


def proj_expr(gs, hs):
    """A `Proj` from the row's group onto the quotient: drop leading factors, reduce factorwise."""
    drop = len(gs) - len(hs)
    assert drop >= 0, (gs, hs)
    rest = gs[drop:]
    assert all(g % h == 0 for g, h in zip(rest, hs)), (gs, hs)
    if len(hs) == 1:
        e = f"Proj.cast {hs[0]} (by decide)"
    else:
        assert len(hs) == 2, hs
        e = f"(Proj.cast {hs[0]} (by decide)).prod (Proj.cast {hs[1]} (by decide))"
    ind = "    "
    lines = [ind + "  " * j + "(projComp (projSnd _ _)" for j in range(drop)]
    lines.append(ind + "  " * drop + "(" + e + ")" + ")" * drop)
    return "\n".join(lines)


def cls_term(cl):
    ws = "[" + ", ".join(f"({p}, {lst(w)})" for p, w in cl["ws"]) + "]"
    return f"⟨{cl['m']}, {lst(cl['fl'])}, {lst(cl['cs'])}, {ws}, {cl['j']}⟩"


def bname(bits, depth):
    return "j" + "".join("1" if (bits >> j) & 1 else "0" for j in range(depth))


def acc_expr(bits, depth):
    """The rows after choosing pairs 1..depth (bit j-1: side of pair j)."""
    e = "acc0"
    for j in range(1, depth + 1):
        side = "N" if (bits >> (j - 1)) & 1 else "E"
        e = f"{side}{j} ++ ({e})" if j > 1 else f"{side}{j} ++ acc0"
    return e


SPLIT_CAP = int(os.environ.get("QS_SPLIT_CAP", 20_000))  # search nodes per declaration


def level_lit(L):
    a, tail, g, num, den = L
    return f"⟨{a}, {lst(tail)}, {g}, {num}, {den}⟩"


def split_text(tag, pr, B, nodes, acc):
    """A branch whose search is split over declarations (`Fincke.fpOK_of_split`, nested by
    `Fincke.fpGo_of_top`): levels and budget as data (`fpPrep`), each top (`fpTop`), each chunk of
    prefixes (`fpGo`)."""
    n = len(B)
    lv, bud = pr.prep(B)
    depth, items = pr.plan(B, lv, [], bud, nodes, SPLIT_CAP)
    lead = f"Fincke.leafOf B{tag}.length B{tag} fl"
    L = [f"/-- Branch {tag[1:] or '(only)'}: levels ({nodes} nodes, split). -/",
         f"def lv{tag} : List Fincke.Level :=\n  [" + ",\n    ".join(level_lit(x) for x in lv) + "]\n",
         f"theorem pre{tag} : Fincke.fpPrep {K_SCALE} {pr.W} ({pr.s} : ℤ) ({pr.S} : ℤ) (Indexed.size H) B{tag}"
         f" lv{tag}\n    ({bud} : ℤ) = true := by\n  decide +kernel\n"]
    counter = [0]

    def emit(pre, depth, items):
        """Theorems for the prefixes below `pre`; returns (list name, proof of `∀ p ∈ list, …`)."""
        names, proofs = [], []
        for it in items:
            if it[0] == "chunk":
                counter[0] += 1
                nm = f"P{tag}_{counter[0]}"
                L.append(f"/-- Prefixes, {it[2]} nodes below them. -/")
                L.append(f"def {nm} : List (List ℤ) :=\n  [" + ", ".join(lst(x) for x in it[1]) + "]\n")
                L.append(f"theorem below_{nm} : ∀ p ∈ {nm}, Fincke.fpGo ({lead}) lv{tag}\n"
                         f"    (B{tag}.length - p.length) p (({bud} : ℤ) - Fincke.pathCost lv{tag} B{tag}.length p)"
                         f" = true := by\n  decide +kernel\n")
                names.append(nm)
                proofs.append(f"below_{nm}")
            else:
                _, p2, (d2, items2) = it
                lname, lproof = emit(p2, d2, items2)
                counter[0] += 1
                k = counter[0]
                L.append(f"theorem top{tag}_{k} : Fincke.fpTop ({lead}) lv{tag} ({lname}) {d2}\n"
                         f"    (B{tag}.length - {len(p2)}) {lst(p2)}\n"
                         f"    (({bud} : ℤ) - Fincke.pathCost lv{tag} B{tag}.length {lst(p2)}) = true := by\n"
                         f"  decide +kernel\n")
                L.append(f"theorem sub{tag}_{k} : Fincke.fpGo ({lead}) lv{tag} (B{tag}.length - {len(p2)})\n"
                         f"    {lst(p2)} (({bud} : ℤ) - Fincke.pathCost lv{tag} B{tag}.length {lst(p2)}) = true :=\n"
                         f"  Fincke.fpGo_of_top ({lproof}) {d2} _ _ _ (by decide) rfl top{tag}_{k}\n")
                counter[0] += 1
                nm = f"P{tag}_{counter[0]}"
                L.append(f"/-- A prefix split further. -/")
                L.append(f"def {nm} : List (List ℤ) := [{lst(p2)}]\n")
                names.append(nm)
                proofs.append(f"(List.forall_mem_singleton.2 sub{tag}_{k})")
        lname = names[-1]
        proof = proofs[-1]
        for nm, pf in zip(reversed(names[:-1]), reversed(proofs[:-1])):
            lname = f"{nm} ++ ({lname})"
            proof = f"List.forall_mem_append.2 ⟨{pf}, {proof}⟩"
        return lname, proof

    lname, lproof = emit([], depth, items)
    L.append(f"theorem top{tag} : Fincke.fpTop ({lead}) lv{tag}\n    ({lname}) {depth} B{tag}.length []"
             f" ({bud} : ℤ) = true := by\n  decide +kernel\n")
    L.append(f"theorem fp{tag} : Fincke.fpOK {K_SCALE} {pr.W} ({pr.s} : ℤ) ({pr.S} : ℤ) (Indexed.size H) B{tag}"
             f" fl = true :=\n  Fincke.fpOK_of_split pre{tag} top{tag}\n    ({lproof})\n")
    L.append(f"/-- Branch {tag[1:] or '(only)'}: {nodes} nodes. -/")
    L.append(f"theorem b{tag} : Bc ({acc}) :=")
    L.append(f"  bconcl_of_branchOK (K := {K_SCALE}) (W := {pr.W}) (B := B{tag}) (C := C{tag})\n"
             f"    (branchOK_of_parts (by decide +kernel) fp{tag})\n")
    return "\n".join(L)


def problem_block(name, pr, stats):
    """The Lean text of one quotient problem (namespace `name`)."""
    q, h, ds = pr.q, pr.h, pr.ds
    hs_t = zmod_type(ds)
    c, k, lam, s = pr.c, pr.k, pr.lam, pr.s
    dem = (f"{q} (Indexed.size H) (Indexed.addIdx H) (({c} : ℕ) : ℤ)\n    "
           f"((({k} : ℕ) : ℤ) + ({lam} : ℤ) * ((({c} : ℕ) : ℤ) - 1))\n    "
           f"(({lam} : ℤ) * (({c} : ℕ) : ℤ)) (({k} : ℕ) : ℤ) ({s} : ℤ)")
    L = [f"namespace {name}\n",
         f"/-- The quotient (c = {c}). -/",
         f"abbrev H := {hs_t}\n",
         f"theorem prime_q : Fact (Nat.Prime {q}) := ⟨by norm_num⟩\n",
         "/-- No vector meets the demands and the rows mod `q`. -/",
         f"abbrev Bc := BConcl {dem}\n",
         "/-- The tree below a list of pairs. -/",
         f"abbrev Tc := TConcl {dem}\n",
         "/-- A leaf fails the demands. -/",
         f"abbrev fl : List ℤ → Bool := fun y => !vecOK {dem.split(' ', 1)[1]} y\n"]
    order = [pr.first] + pr.rest_selfs + pr.rest_pairs
    cname = {}
    for idx, ci in enumerate(order):
        cname[ci] = f"cl{idx}"
        cl = pr.cls[ci]
        kind = "self-inverse" if ci in pr.selfs else "pair"
        L.append(f"/-- Class {idx}: order {cl['m']}, f = {len(cl['fl'])}, {kind}. -/")
        L.append(f"def cl{idx} : Cls := {cls_term(cl)}\n")
    rest = pr.rest_pairs
    for j, ci in enumerate(rest, 1):
        L.append(f"/-- The two sides of pair {j}. -/")
        L.append(f"def E{j} : List (List ℤ) := rowsE {q} (Indexed.size H) {lst(ds)} {cname[ci]}\n")
        L.append(f"/-- The two sides of pair {j}. -/")
        L.append(f"def N{j} : List (List ℤ) := rowsN {q} (Indexed.size H) {lst(ds)} {cname[ci]}\n")
    selfs_l = "[" + ", ".join(cname[ci] for ci in pr.rest_selfs) + "]"
    pairs_l = "[" + ", ".join(cname[ci] for ci in rest) + "]"
    L.append("/-- The first pair's `E` side and the self-inverse classes. -/")
    L.append(f"def acc0 : List (List ℤ) :=\n  rowsE {q} (Indexed.size H) {lst(ds)} {cname[pr.first]} ++\n"
             f"    ({selfs_l} : List Cls).flatMap (rowsE {q} (Indexed.size H) {lst(ds)})\n")
    P1 = len(rest)
    for bits, B, C, nodes in stats:
        tag = bname(bits, P1)
        L.append(f"/-- Branch {tag[1:] or '(only)'}: basis. -/")
        L.append(f"def B{tag} : List (List ℤ) :=\n  {packed_text(B, h)}\n")
        L.append(f"/-- Branch {tag[1:] or '(only)'}: `Γ = C B`. -/")
        L.append(f"def C{tag} : List (List ℤ) :=\n  {packed_text(C, h)}\n")
        if nodes <= SPLIT_CAP:
            L.append(f"/-- Branch {tag[1:] or '(only)'}: {nodes} nodes. -/")
            L.append(f"theorem b{tag} : Bc ({acc_expr(bits, P1)}) :=")
            L.append(f"  bconcl_of_branchOK (K := {K_SCALE}) (W := {pr.W}) (B := B{tag}) (C := C{tag})\n"
                     f"    (by decide +kernel)\n")
        else:
            L.append(split_text(tag, pr, B, nodes, acc_expr(bits, P1)))
    prs_full = [f"(E{j}, N{j})" for j in range(1, P1 + 1)]
    for bits in range(2 ** P1):
        tag = bname(bits, P1)
        L.append(f"theorem t{tag} : Tc [] ({acc_expr(bits, P1)}) := tconcl_nil b{tag}\n")
    for depth in range(P1 - 1, -1, -1):
        prs = "[" + ", ".join(prs_full[depth:]) + "]"
        for bits in range(2 ** depth):
            tag = bname(bits, depth)
            l0 = bname(bits, depth + 1)
            l1 = bname(bits | (1 << depth), depth + 1)
            L.append(f"theorem t{tag} : Tc {prs}\n    ({acc_expr(bits, depth)}) :=\n"
                     f"  tconcl_cons t{l0} t{l1}\n")
    L.append("/-- No vector on `H` meets the demands with sum `s`. -/")
    L.append(f"theorem noVec : ∀ b : H → ℤ, Demands {c} {k} ({lam} : ℤ) b → ∑ x, b x = ({s} : ℤ) →\n"
             f"    False :=")
    L.append(f"  no_vector_of_split (hq := prime_q) (by norm_num) (ds := {lst(ds)}) (c0 := {cname[pr.first]})\n"
             f"    (selfs := {selfs_l}) (pairs := {pairs_l}) (by decide +kernel) (by decide +kernel) tj\n")
    L.append(f"end {name}\n")
    return "\n".join(L)


def wrap(text, width=96, indent="  "):
    """Break a long list literal at commas so lines stay under 100 characters."""
    out, cur = [], ""
    for tok in text.split(", "):
        piece = tok if not cur else cur + ", " + tok
        if len(piece) > width and cur:
            out.append(cur + ",")
            cur = tok
        else:
            cur = piece
    out.append(cur)
    return ("\n" + indent + "  ").join(out)


def row_theorem(row, name, pr):
    gs = row["gs"]
    g_t = zmod_type(gs)
    pe = proj_expr(gs, pr.ds)
    # `Fintype.card_prod` is an unused simp argument (a linter warning) when `G` is cyclic
    card_args = "ZMod.card" if len(gs) == 1 else "Fintype.card_prod, ZMod.card"
    rid = row["id"].lower()
    return (f"/-- {row['id']}: no SDS ({row['v']}, {row['k']}, {row['lam']}) in `{g_t}` "
            f"(quotient `{zmod_type(pr.ds)}`, q = {pr.q}). -/\n"
            f"theorem {rid}_not_hasSDS : ¬ HasSDS ({g_t}) {row['k']} {row['lam']} :=\n"
            f"  not_hasSDS_of_quot\n{pe}\n    {pr.c} {pr.s}\n"
            f"    (by simp [{card_args}]) (by norm_num [Fintype.card_prod, ZMod.card])\n"
            f"    {name}.noVec\n")


def wrap_lines(text, limit=100):
    """Break every line over `limit` characters at a space (after a comma or before `++`), the
    continuation indented four more than the line."""
    out = []
    for line in text.split("\n"):
        ind = len(line) - len(line.lstrip())
        while len(line) > limit:
            cut = -1
            for j in range(limit - 1, ind + 8, -1):
                if line[j] == " " and (line[j - 1] == "," or line[j + 1:j + 3] == "++"):
                    cut = j
                    break
            if cut < 0:
                for j in range(limit - 1, ind + 8, -1):
                    if line[j] == " ":
                        cut = j
                        break
            assert cut > 0, line[:120]
            out.append(line[:cut])
            line = " " * (ind + 4) + line[cut + 1:]
        out.append(line)
    return "\n".join(out)


def write(folder, module, ids):
    out = LEAN / folder / f"{module}.lean"
    assert not out.exists(), out
    rng = random.Random(25)
    rows = load_rows(ids)
    probs = {}
    for row in rows:
        key = (tuple(row["hs"]), row["q"], row["v"], row["k"], row["lam"])
        probs.setdefault(key, []).append(row)
    blocks, thms = [], []
    for key, prow in probs.items():
        pr = Problem(list(key[0]), key[1], key[2], key[3], key[4])
        pr.classes(rng)
        stats, tot = [], 0
        for bits, rws in pr.branches():
            E, B, C = pr.branch_cert(rws)
            ok, nodes, tests = pr.search(B)
            assert ok, (prow[0]["id"], bits)
            stats.append((bits, B, C, nodes))
            tot += nodes
        name = prow[0]["id"]
        blocks.append(problem_block(name, pr, stats))
        for row in prow:
            thms.append(row_theorem(row, name, pr))
        print(f"{name}: H = {zmod_type(pr.ds)}, q = {pr.q}, {len(stats)} branches, {tot} nodes "
              f"({', '.join(r['id'] for r in prow)})", flush=True)
    ids_s = ", ".join(r["id"] for r in rows)
    head = (f"module\n\npublic import SignedDifferenceSets.QuotSplit\n\n/-!\n"
            f"# I25 rows: the mod-`q` split on a quotient, closed by lattice enumeration ({module})\n\n"
            f"{wrap(ids_s, 96, '')}.\nPer quotient problem: the classes (`Cls`), each branch's "
            f"basis `B` and `C` (`branchOK` by\n`decide +kernel`), the tree joined by `tconcl_cons`, "
            f"then `no_vector_of_split`; each row by\n`not_hasSDS_of_quot`. Generated by "
            f"`solver/quotsplitrows.py`.\n-/\n\n@[expose] public section\n\n"
            f"namespace SignedDifferenceSets.{folder}.{module}\n\nopen SignedDifferenceSets.QuotSplit SignedDifferenceSets.ModQSplit\n\n"
            f"set_option maxRecDepth 100000\n-- one kernel check at a time\nset_option Elab.async false\n\n")
    text = head + "\n".join(blocks) + "\n" + "\n".join(thms) + f"\nend SignedDifferenceSets.{folder}.{module}\n"
    text = wrap_lines(text)
    long = [i for i, l in enumerate(text.splitlines(), 1) if len(l) > 100]
    assert not long, long[:5]
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding="utf-8")
    print("wrote", out, len(text), "bytes")


def write_tests():
    """`Tests/QuotSplit.lean`: the exists control O108 and broken certificates."""
    out = LEAN / "Tests" / "QuotSplit.lean"
    assert not out.exists(), out
    rng = random.Random(25)
    # O108: SDS (39, 30, 3) in ZMod 39; its contraction to ZMod 13 (c = 3), q = 3 (R57's controls)
    y = [3, 0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 3, 0]
    pr = Problem([13], 3, 39, 30, 3)
    pr.classes(rng)
    assert not pr.fails(y)
    q, h = pr.q, pr.h
    yrows = None
    for bits, rows in pr.branches():
        if all(sum(a * b for a, b in zip(r, y)) % q == 0 for r in rows):
            yrows = (bits, rows)
            break
    assert yrows, "y in no branch"
    bits, rows = yrows
    E, B, C = pr.branch_cert(rows)
    ok, nodes, tests = pr.search(B)
    assert not ok, "the search must reach y"
    order = [pr.first] + pr.rest_selfs + pr.rest_pairs
    names = {ci: f"cl{i}" for i, ci in enumerate(order)}
    rest = pr.rest_pairs
    acc = f"rowsE 3 13 [13] {names[pr.first]}"
    for j, ci in enumerate(rest):
        side = "rowsN" if (bits >> j) & 1 else "rowsE"
        acc = f"{side} 3 13 [13] {names[ci]} ++ ({acc})"
    bb, bo, bp = packed(B)
    cb, co, cp = packed(C)
    Bbad = [list(r) for r in B]
    Bbad[0][0] += 1
    Cbad = [list(r) for r in C]
    Cbad[h - 1][0] += 1
    bbb, bbo, bbp = packed(Bbad)
    cbb, cbo, cbp = packed(Cbad)
    cls_defs = []
    for ci in order:
        cl = pr.cls[ci]
        cls_defs.append(f"/-- A class of characters of `ZMod 13` mod 3. -/\ndef {names[ci]} : Cls := {cls_term(cl)}\n")
    bad_cl = dict(pr.cls[pr.first])
    p0, w0 = bad_cl["ws"][0]
    w_bad = list(w0) + [0] * (len(bad_cl["fl"]) - len(w0))
    w_bad[0] = (w_bad[0] + 1) % q
    bad_cl["ws"] = [(p0, w_bad)] + bad_cl["ws"][1:]
    dem = "3 (Indexed.size (ZMod 13)) (Indexed.addIdx (ZMod 13)) 3 (30 + 3 * (3 - 1)) (3 * 3) 30 12"
    text = f"""module

public import SignedDifferenceSets.QuotSplit

/-!
# Tests for `QuotSplit` and `Fincke` (I25)

The exists control: the set `O108` (39, 30, 3) in `ZMod 39` contracts to `y` on `ZMod 13`
(c = 3), which meets the demands (`vecOK`) and the rows mod 3 of one branch; that branch's
lattice certificate checks, and its search reaches `y`, so `branchOK` is `false` (no false
closing). Broken certificates are refused: a changed basis entry, a changed `C` entry, a changed
LDLᵀ row, a changed Bézout certificate. Generated by `solver/quotsplitrows.py test`.
-/

@[expose] public section

namespace SignedDifferenceSets.Tests.QuotSplit

open SignedDifferenceSets.QuotSplit SignedDifferenceSets.ModQSplit

set_option maxRecDepth 100000

{chr(10).join(cls_defs)}
/-- The branch that holds `y`. -/
def rows : List (List ℤ) := {acc}

/-- The contraction of `O108` to `ZMod 13`. -/
def y : List ℤ := {lst(y)}

/-- The branch's basis. -/
def B : List (List ℤ) :=
  {packed_text(B, 13)}

/-- `Γ = C B`. -/
def C : List (List ℤ) :=
  {packed_text(C, 13)}

/-- `B` with one entry changed. -/
def Bbad : List (List ℤ) :=
  {packed_text(Bbad, 13)}

/-- `C` with one entry changed. -/
def Cbad : List (List ℤ) :=
  {packed_text(Cbad, 13)}

/-- The first class with its first Bézout certificate changed. -/
def clBad : Cls := {cls_term(bad_cl)}

/-- The failing test of a leaf: not `vecOK`. -/
def fails (z : List ℤ) : Bool :=
  !vecOK 13 (Indexed.addIdx (ZMod 13)) 3 (30 + 3 * (3 - 1)) (3 * 3) 30 12 z

-- the control meets the demands and the branch's rows mod 3
example : vecOK 13 (Indexed.addIdx (ZMod 13)) 3 (30 + 3 * (3 - 1)) (3 * 3) 30 12 y = true := by
  decide +kernel

example : rows.all (fun r => ModQSplit.dotZ r (fun i => y.getD i 0) % 3 == 0) = true := by
  decide +kernel

-- the classes check
example : ({names[order[0]]} :: {"[" + ", ".join(names[ci] for ci in order[1:]) + "]"}).all
    (clsOK 3 13 (Indexed.addIdx (ZMod 13)) [13]) = true := by
  decide +kernel

-- the lattice certificate checks, and the search reaches `y`: no false closing
example : echelonOK 13 (rref 3 13 rows) = true := by decide +kernel

example : (List.range 13).all (fun i => (C.getD i []).length == B.length &&
    gammaRow 3 13 (rref 3 13 rows) i == Fincke.comb (C.getD i []) B) = true := by decide +kernel

example : Fincke.fpOK {K_SCALE} {pr.W} 12 (30 + 3 * (3 - 1)) 13 B fails = false := by decide +kernel

example : branchOK 3 13 {K_SCALE} {pr.W} 12 (30 + 3 * (3 - 1)) fails rows B C = false := by
  decide +kernel

-- broken certificates are refused
example : branchOK 3 13 {K_SCALE} {pr.W} 12 (30 + 3 * (3 - 1)) fails rows Bbad C = false := by
  decide +kernel

example : branchOK 3 13 {K_SCALE} {pr.W} 12 (30 + 3 * (3 - 1)) fails rows B Cbad = false := by
  decide +kernel

example : clsOK 3 13 (Indexed.addIdx (ZMod 13)) [13] clBad = false := by decide +kernel

/-- The Gram matrix of `B`'s embedded rows. -/
def G (i j : ℕ) : ℚ := Fincke.gram {pr.W} B i j

/-- `u` of `B`. -/
def u (i : ℕ) : ℚ := Fincke.uOf {pr.W} 12 B i

example : Fincke.ldlOK 13 G u (Fincke.ldlRows 13 G u) = true := by decide +kernel

/-- The LDLᵀ rows with `D_1` changed. -/
def Rbad : List Fincke.LRow :=
  (Fincke.ldlRows 13 G u).set 1 (((Fincke.ldlRows 13 G u).getD 1 Fincke.LRow.dflt).1,
    ((Fincke.ldlRows 13 G u).getD 1 Fincke.LRow.dflt).2.1 + 1,
    ((Fincke.ldlRows 13 G u).getD 1 Fincke.LRow.dflt).2.2)

example : Fincke.ldlOK 13 G u Rbad = false := by decide +kernel

end SignedDifferenceSets.Tests.QuotSplit
"""
    long = [i for i, l in enumerate(text.splitlines(), 1) if len(l) > 100]
    assert not long, long[:5]
    out.write_text(text, encoding="utf-8")
    print("wrote", out, "branch", bits, "nodes", nodes)


if __name__ == "__main__":
    if sys.argv[1] == "plan":
        plan(sys.argv[2:])
    elif sys.argv[1] == "write":
        write(sys.argv[2], sys.argv[3], sys.argv[4:])
    elif sys.argv[1] == "test":
        write_tests()
