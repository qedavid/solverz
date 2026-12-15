"""R146: the statements of Appendix A.5 and A.6 tested on the stored sets of objects/ (every set is first rechecked
as a signed difference set). Each test prints how many (set, configuration) pairs met the hypotheses and how many
violated a conclusion or a step of the printed proof."""
import sys
from itertools import product
from math import gcd, lcm
import numpy as np
from common import *

OBJ = []
for o in all_objects():
    dims, v, k, lam, D = load(o)
    assert is_sds(D, k, lam), o
    E = split(D)
    qs = E.shape
    ps = [min(factor(q)) if q > 1 else 1 for q in qs]
    OBJ.append((o, v, k, lam, E, qs, ps))
print("sets:", len(OBJ), "all signed difference sets")


def red(E, ax, d):
    q = E.shape[ax]
    A = np.moveaxis(E, ax, 0).reshape((q // d, d) + tuple(s for i, s in enumerate(E.shape) if i != ax)).sum(axis=0)
    return np.moveaxis(A, 0, ax)


def mult(E, t):
    """A with A[x] = E[t x]."""
    return E[np.ix_(*[(t * np.arange(q)) % q for q in E.shape])]


def lines_of(A, p):
    """A on Z_p x Z_p x V (first two axes). Yields (a, b), ell with ell[c, y...] the line sums along L = <(a,b)>."""
    for (a, b) in [(1, j) for j in range(p)] + [(0, 1)]:
        ell = np.zeros((p,) + A.shape[2:], dtype=np.int64)
        for i in range(p):
            for j in range(p):
                ell[(b * i - a * j) % p] += A[i, j]
        yield (a, b), ell


def settingL(E, qs, ps, p):
    """Axes of the two factors C_p if the Sylow p-subgroup is Z_p x Z_p, moved to the front; else None."""
    ax = [i for i, r in enumerate(ps) if r == p]
    if len(ax) != 2 or any(qs[i] != p for i in ax):
        return None
    A = np.moveaxis(E, ax, [0, 1])
    return A


# ---- Theorem "coset counts on Z_3^2" and Johnson's bound 6|s| + k <= 3v + 4 lambda
n_ok = n_bad = 0
for (o, v, k, lam, E, qs, ps) in OBJ:
    n = k - lam
    A = settingL(E, qs, ps, 3)
    if A is None or n % 9:
        continue
    expV = lcm(*[q for q, r in zip(qs, ps) if r != 3] or [1])
    if not selfconj(3, expV):
        continue
    s = int(E.sum())
    V = A.shape[2:]
    nV = int(np.prod(V)) if V else 1
    S = A.sum(axis=(0, 1)).reshape(-1)
    K = np.abs(A).sum(axis=(0, 1)).reshape(-1)
    ok = all(x % 3 == 0 and abs(x) <= 9 for x in S)
    Dl = [int(x) // 3 for x in S]
    u = [sum(1 for d in Dl if abs(d) == j) for j in range(4)]
    ok &= u[1] + u[2] + u[3] <= nV and 9 * (u[1] + 4 * u[2] + 9 * u[3]) == k + 8 * lam
    ok &= k <= 8 * nV + u[1] - 2 * u[2] + u[3] and abs(s) <= 3 * (u[1] + 2 * u[2] + 3 * u[3])
    ok &= all((kk - d) % 2 == 0 and (abs(d) != 2 or kk <= 6) and (d != 0 or kk <= 8) for kk, d in zip(K, Dl))
    ok &= 6 * abs(s) + k <= 3 * v + 4 * lam
    for _, ell in lines_of(A, 3):
        ok &= bool(((ell - ell[0]) % 3 == 0).all())
    n_ok += ok
    n_bad += not ok
print("Thm coset counts on Z_3^2 (and 6|s|+k <= 3v+4 lambda): sets", n_ok + n_bad, "violations", n_bad)

# ---- Proposition "ownership": the steps of the proof, and "line signs"
cnt = {"own": 0, "own_bad": 0, "eqn'": 0, "single": 0, "D": 0, "D_bad": 0}
for (o, v, k, lam, E, qs, ps) in OBJ:
    n = k - lam
    s = int(E.sum())
    for p in sorted(set(ps)):
        if p == 1 or n % (p * p) or n == 0:
            continue
        A = settingL(E, qs, ps, p)
        if A is None:
            continue
        Vq = [q for q, r in zip(qs, ps) if r != p]
        expV = lcm(*Vq or [1])
        if not selfconj(p, expV):
            continue
        n1 = n // (p * p)
        Vshape = A.shape[2:]
        nV = int(np.prod(Vshape)) if Vshape else 1
        A2 = A.reshape(p, p, nV)
        cnt["own"] += 1
        ok = True
        idx = np.arange(nV).reshape(Vshape) if Vshape else np.zeros((), dtype=int)
        SLs = []
        for (a, b), ell in lines_of(A2, p):
            ok &= bool(((ell - ell[0]) % p == 0).all()) and bool((np.abs(ell) <= p).all())
            SL = [y for y in range(nV) if len(set(ell[:, y])) > 1]
            SLs.append(SL)
            ok &= len(SL) <= n1 and (n1 == 0 or len(SL) >= 1)
            # (a) fails for S_L: for g != 0 the number of y in S with y+g in S is never 1
            if Vshape:
                ind = np.zeros(nV, dtype=np.int64)
                ind[SL] = 1
                ind = ind.reshape(Vshape)
                R = autocorr(ind)
                R[tuple(0 for _ in Vshape)] = 0
                ok &= not bool((R == 1).any())
            if len(SL) == n1 and n1 >= 1:
                cnt["eqn'"] += 1
                e = (ell - ell[0]) // p
                sig = e.sum(axis=0)
                ok &= all(sig[y] % p in (1, p - 1) for y in SL) and all(sig[y] == 0 for y in range(nV) if y not in SL)
                if Vshape:
                    R = autocorr(sig.reshape(Vshape))
                    R[tuple(0 for _ in Vshape)] = 0
                    ok &= bool((R % p == 0).all())
            if len(SL) == 1:
                cnt["single"] += 1
                l1 = ell[:, SL[0]]
                ac = [int((l1 * np.roll(l1, -i)).sum()) for i in range(p)]
                ok &= all(ac[0] - ac[i] == p * p * n1 for i in range(1, p))
        cnt["own_bad"] += not ok
        # line signs
        m = isqrt_exact(n1)
        if m is None or m == 0 or m % p == 0 or nV < 2 or gcd(nV, m) != 1:
            continue
        if not all(selfconj(r, expV) and selfconj(r, p) for r in factor(m)):
            continue
        cnt["D"] += 1
        ok = True
        aV = A2.sum(axis=(0, 1))
        big = [y for y in range(nV) if aV[y] != np.bincount(aV - aV.min()).argmax() + aV.min()]
        ok &= len(big) == 1
        if ok:
            y0 = big[0]
            b = int(aV[(y0 + 1) % nV])
            eps0 = (int(aV[y0]) - b) // (p * m)
            ok &= abs(eps0) == 1 and b % p == 0 and nV * b + eps0 * p * m == s
            Dl = aV // p
            epsL = []
            for (a_, b_), ell in lines_of(A2, p):
                ok &= int(((ell - Dl) ** 2).sum()) == p * (p - 1) * m * m
                Y = ell.sum(axis=1)
                bl = np.bincount(Y - Y.min()).argmax() + Y.min()
                sp = [i for i in range(p) if Y[i] != bl]
                ok &= len(sp) == 1
                if len(sp) != 1:
                    break
                e = (int(Y[sp[0]]) - int(bl)) // (p * m)
                ok &= abs(e) == 1 and p * int(bl) + e * p * m == s
                ok &= int((ell[sp[0]] - Dl).sum()) == e * (p - 1) * m
                epsL.append(e)
            ok &= (s - p * m * sum(epsL)) % (p * p) == 0
        cnt["D_bad"] += not ok
print("Prop ownership (proof steps): configurations", cnt["own"], "of them lines with |S_L| = n'", cnt["eqn'"],
      "lines with |S_L| = 1", cnt["single"], "violations", cnt["own_bad"])
print("Prop line signs (proof steps): configurations", cnt["D"], "violations", cnt["D_bad"])

# ---- Setting (C): centre dichotomy and "no channel"
c1 = c2 = cbad = cI = cII = cT = cTbad = 0
for (o, v, k, lam, E, qs, ps) in OBJ:
    n = k - lam
    if n <= 0:
        continue
    for ip, ir in product(range(len(qs)), repeat=2):
        p, r = ps[ip], ps[ir]
        if p == r or p == 1 or r == 1 or n % r == 0:
            continue
        # the contraction to Z_p x Z_r through these two coordinates
        a = E
        for ax in range(len(qs)):
            if ax == ip:
                a = red(a, ax, p)
            elif ax == ir:
                a = red(a, ax, r)
            else:
                a = red(a, ax, 1)
        a = np.moveaxis(a, [ip, ir], [0, 1]).reshape(p, r)
        c = v // (p * r)
        ar = a.sum(axis=0)
        for t in range(1, p * r):
            if gcd(t, p * r) != 1 or t % p != 1 or t % r == 1:
                continue
            if not all(in_decomp(t, q, p * r) for q in factor(n)):
                continue
            c1 += 1
            tw = (t * np.arange(r)) % r
            # (A.prchannel): a(i, t w) = a(i, w - g') + C(w)
            gs = [g for g in range(r) if all(len(set(a[:, tw[w]] - a[:, (w - g) % r])) == 1 for w in range(r))]
            if not gs:
                cbad += 1
                continue
            first = any(all((a[:, (tw[w] + z) % r] == a[:, (w + z) % r]).all() for w in range(r)) for z in range(r))
            second = len(set(x % p for x in ar)) == 1
            cI += first
            cII += second and not first
            if not (first or second) or (second and not first and n % (p * p)):
                cbad += 1
            # no channel: y = d / q after the translation that makes d(i, t w) = d(i, w)
            q = p if (n % (p * p) == 0 and selfconj(p, r)) else 1
            d = a - a[0]
            zs = [z for z in range(r) if all((d[:, (tw[w] + z) % r] == d[:, (w + z) % r]).all() for w in range(r))]
            cT += 1
            okT = bool(zs) and bool((d % q == 0).all())
            if okT:
                y = np.roll(d, -zs[0], axis=1) // q
                B = (2 * c) // q
                okT &= bool((np.abs(y) <= B).all()) and int((y.max(axis=0) - y.min(axis=0)).max()) <= B
                R = autocorr(y)
                R[0, 0] -= n // (q * q)
                okT &= bool((R == R[0]).all())
            cTbad += not okT
print("Setting (C): (set, quotient Z_p x Z_r, t) triples", c1, "first alternative", cI, "second only", cII,
      "violations of (A.prchannel)/dichotomy", cbad, "| no channel: tested", cT, "violations", cTbad)

# ---- Tomography modulo 4 (a), on quotients Z_2^2 x V (V the odd part)
t5 = t5bad = 0
for (o, v, k, lam, E, qs, ps) in OBJ:
    n = k - lam
    two = [i for i, r in enumerate(ps) if r == 2]
    if len(two) < 2:
        continue
    for i1 in range(len(two)):
        for i2 in range(i1 + 1, len(two)):
            a = E
            for ax in range(len(qs)):
                if ax in (two[i1], two[i2]):
                    a = red(a, ax, 2)
                elif ps[ax] == 2:
                    a = red(a, ax, 1)
            a = np.moveaxis(a, [two[i1], two[i2]], [0, 1])
            a = a.reshape(2, 2, -1)
            X = {(e1, e2): sum((-1) ** (e1 * i + e2 * j) * a[i, j] for i in range(2) for j in range(2))
                 for e1 in range(2) for e2 in range(2)}
            ok = True
            for tau in [(0, 1), (1, 0), (1, 1)]:
                ok &= int((X[tau] ** 2).sum()) == n == int(X[tau].sum()) ** 2
                ok &= bool(((X[tau] - X[(0, 0)]) % 2 == 0).all())
            ok &= bool((sum(X.values()) % 4 == 0).all())
            t5 += 1
            t5bad += not ok
print("Prop tomography modulo 4 (a): (set, quotient) pairs", t5, "violations", t5bad)

# ---- Split search: p0 the generator of a factor C_2, S the product of the other factors
t8 = t8bad = 0
for (o, v, k, lam, E, qs, ps) in OBJ:
    n = k - lam
    for ax in [i for i, q in enumerate(qs) if q == 2]:
        A = np.moveaxis(E, ax, 0)
        W = A[0] - A[1]
        R = autocorr(W) if W.ndim else None
        ok = bool((np.abs(W) <= 2).all())
        if R is not None:
            z = tuple(0 for _ in W.shape)
            ok &= R[z] == n
            R[z] = 0
            ok &= not R.any()
        t8 += 1
        t8bad += not ok
print("Prop split search (S of index 2): (set, p0) pairs", t8, "violations", t8bad)

# ---- Spike rule
t6 = t6h = t6bad = 0
for (o, v, k, lam, E, qs, ps) in OBJ:
    n = k - lam
    if qs.count(2) != 1 or sum(1 for r in ps if r == 2) != 1:
        continue
    m = isqrt_exact(n)
    if m is None or m == 0 or m % 2:
        continue
    A = np.moveaxis(E, qs.index(2), 0)
    Vq = [q for q in qs if q != 2]
    Vp = [r for r, q in zip(ps, qs) if q != 2]
    nV = int(np.prod(Vq))
    if gcd(nV, n) != 1:
        continue
    s = int(E.sum())
    W = A[0] - A[1]
    for ax, (q, p) in enumerate(zip(Vq, Vp)):
        if q != p or Vp.count(p) != 1:
            continue
        Q = nV // p
        if Q <= 1:
            continue
        expQ = lcm(*[x for i, x in enumerate(Vq) if i != ax])
        if not (all(selfconj(r, p) for r in factor(m)) and selfconj(2, expQ)):
            continue
        expV = lcm(*Vq)
        ts = [t for t in range(1, expV) if gcd(t, nV) == 1 and t % p != 1 and
              all(any((t - r ** f) % expV == 0 for f in range(expV)) for r in factor(n))]
        if not ts:
            continue
        t6 += 1
        hyp = True
        for eps in (1, -1):
            if (s - eps * m) % p == 0:
                beta = (s - eps * m) // p
                if abs(beta) <= 2 * Q and abs(beta + 2 * eps * m) <= 2 * Q:
                    hyp = False
        if hyp:
            t6h += 1
            t6bad += bool((W % 2).any())
print("Prop spike rule: (set, P) pairs in the setting", t6, "with the hypothesis on beta", t6h, "violations", t6bad)

# ---- Two-adic normal form on U x Z_r (U the Sylow 2-subgroup, Z_r one odd cyclic factor or r = 1)
t7 = t7bad = 0
for (o, v, k, lam, E, qs, ps) in OBJ:
    n = k - lam
    q = isqrt_exact(n)
    if q is None or q < 2 or factor(q) != {q: 1}:
        continue
    two = [i for i, r in enumerate(ps) if r == 2]
    if not two or v % q == 0:
        continue
    expU = max(qs[i] for i in two)
    if (q + 1) % expU:
        continue
    for ir in [None] + [i for i, r in enumerate(ps) if r not in (1, 2)]:
        r = qs[ir] if ir is not None else 1
        es = [e for e in range(0, 4 * r * expU + 1) if pow(q, e, r) == 1 % r and (pow(q, e, expU) + 1) % expU == 0]
        if not es:
            continue
        a = E
        for ax in range(len(qs)):
            if ax not in two and ax != ir:
                a = red(a, ax, 1)
        keep = two + ([ir] if ir is not None else [])
        Y = np.moveaxis(a, keep, list(range(len(keep))))
        Y = Y.reshape(tuple(qs[i] for i in two) + (r,))
        nU = int(np.prod([qs[i] for i in two]))
        sY = int(Y.sum())
        if any((sY - e * q) % nU == 0 and ((sY - e * q) // nU) % r == 0 for e in (1, -1)):
            continue
        t7 += 1
        found = False
        for sh in product(*[range(x) for x in Y.shape]):
            for sg in (1, -1):
                Z = sg * np.roll(Y, sh, axis=tuple(range(Y.ndim)))
                neg = Z[np.ix_(*[(-np.arange(x)) % x for x in Z.shape[:-1]] + [np.arange(r)])]
                mq = Z[np.ix_(*[np.arange(x) for x in Z.shape[:-1]] + [(q * np.arange(r)) % r])]
                if not ((neg == Z).all() and (mq == Z).all()):
                    continue
                ZU = Z.sum(axis=-1)
                z0 = tuple(0 for _ in ZU.shape)
                beta = int(ZU[z0]) - q
                T = np.full(ZU.shape, beta)
                T[z0] += q
                if (ZU == T).all() and (r == 1 or beta % r):
                    found = True
        t7bad += not found
print("Prop two-adic normal form: (set, quotient U x Z_r) pairs", t7, "without a normal form", t7bad)

# ---- Halved join: H = C_{2^j} x K (one 2-factor, the odd part), epsilon the reduction mod 2 of another 2-factor
t10 = t10bad = 0
for (o, v, k, lam, E, qs, ps) in OBJ:
    n = k - lam
    if n <= 0 or n % 4:
        continue
    m2 = n // 4
    m = isqrt_exact(m2)
    if m is None or len(factor(m2)) > 1:
        continue
    two = [i for i, r in enumerate(ps) if r == 2]
    odd = [i for i, r in enumerate(ps) if r not in (1, 2)]
    expK = lcm(*[qs[i] for i in odd] or [1])
    if len(two) < 2 or not selfconj(2, expK):
        continue
    for ih in two:
        for ie in two:
            if ie == ih:
                continue
            nHbar = (qs[ih] // 2) * int(np.prod([qs[i] for i in odd] or [1]))
            if m2 > 1 and nHbar % min(factor(m2)) == 0:
                continue
            a = E
            for ax in two:
                if ax == ih:
                    a = red(a, ax, qs[ih] // 2)
                elif ax == ie:
                    a = red(a, ax, 2)
                else:
                    a = red(a, ax, 1)
            a = np.moveaxis(a, ie, 0)
            abar, Xbar = a[0] + a[1], a[0] - a[1]
            c = v // (2 * nHbar)
            ok = bool((abar % 2 == 0).all()) and bool((Xbar % 2 == 0).all())
            if ok:
                Z, Z1 = abar // 2, Xbar // 2
                s = int(E.sum())
                ok &= 2 * int(Z.sum()) == s and abs(int(Z1.sum())) == m
                ok &= bool((np.abs(Z) + np.abs(Z1) <= c).all())
                ok &= 2 * int(np.abs(Z).sum()) <= k and 2 * int(np.abs(Z1).sum()) <= k
                if Z.ndim:
                    R = autocorr(Z1)
                    z = tuple(0 for _ in Z.shape)
                    ok &= R[z] == m2
                    R[z] = 0
                    ok &= not R.any()
                    R = autocorr(Z)
                    R[z] -= m2
                    ok &= bool((2 * R == lam * c).all())
            t10 += 1
            t10bad += not ok
print("Prop halved join: (set, H, epsilon) triples", t10, "violations", t10bad)

# ---- Fixed translates: (A.orbitsum) for D, D^2, D(x)D(x+y); cross-link (c); non-cyclic complements
t9 = t9bad = t9t = 0
for (o, v, k, lam, E, qs, ps) in OBJ:
    n = k - lam
    if n == 0 or gcd(v, n) != 1 or v > 2000:
        continue
    ex = lcm(*qs)
    T = [t for t in range(2, ex) if gcd(t, v) == 1 and all(any((t - r ** f) % ex == 0 for f in range(ex))
                                                                 for r in factor(abs(n)))]
    if not T:
        continue
    s = int(E.sum())
    # the translate with sum D(x) x = 0
    F = None
    for sh in product(*[range(q) for q in qs]):
        Fc = np.roll(E, sh, axis=tuple(range(len(qs))))
        if all((mult(Fc, t) == Fc).all() for t in T):
            F = Fc
            break
    t9 += 1
    if F is None:
        t9bad += 1
        continue
    pts = list(product(*[range(q) for q in qs]))
    for t in T[:6]:
        fix = [x for x in pts if all((t * xi - xi) % q == 0 for xi, q in zip(x, qs))]
        fs = set(fix)
        g = 0
        seen = set()
        for x in pts:
            if x in fs or x in seen:
                continue
            L, y = 0, x
            while y not in seen:
                seen.add(y)
                y = tuple((t * yi) % q for yi, q in zip(y, qs))
                L += 1
            g = gcd(g, L)
        if g in (0, 1):
            continue
        t9t += 1
        sig = sum(int(F[x]) for x in fix)
        ok = (sig - s) % g == 0 and (sum(int(F[x]) ** 2 for x in fix) - k) % g == 0
        for y in fix[1:8]:
            ok &= (sum(int(F[x]) * int(F[tuple((xi + yi) % q for xi, yi, q in zip(x, y, qs))]) for x in fix) - lam) % g == 0
        qq = v // len(fix)
        ok &= (qq - 1) * sig * sig + (s - sig) ** 2 <= (qq - 1) * (n + lam * len(fix))
        t9bad += not ok
print("Fixed translates: sets with gcd(v,n) = 1 and a multiplier", t9, "; (set, t) pairs with g > 1:", t9t,
      "violations of (A.orbitsum) for D, D^2, D(x)D(x+y) or of (c)", t9bad)

# ---- Non-cyclic complements (dagger): hypotheses met by a stored set?
ta = tabad = tb = tbbad = 0
for (o, v, k, lam, E, qs, ps) in OBJ:
    n = k - lam
    if n == 0:
        continue
    ex = lcm(*qs)
    for ip, (q, p) in enumerate(zip(qs, ps)):
        if p in (1, 2) or ps.count(p) != 1:
            continue
        nH = v // q
        if gcd(n, nH) != 1:
            continue
        expH = ex // q
        ts = [t for t in range(1, ex) if gcd(t, ex) == 1 and t % expH == 1 % expH and
              all(in_decomp(t, r, ex) for r in factor(abs(n)))]
        if q == p:
            def prim(t):
                x, c = t % p, 1
                while x != 1:
                    x, c = x * t % p, c + 1
                return c == p - 1
            ts = [t for t in ts if prim(t)]
            if not ts:
                continue
            # hypothesis on n/p and on the delta: only the simplest case is tested, gcd(p-1, |H|) = 1 (no delta)
            if n % p == 0 and isqrt_exact(n // p) is not None:
                continue
            if gcd(p - 1, nH) != 1:
                continue
            ta += 1
            A = np.moveaxis(E, ip, 0).reshape(p, -1)
            # a translate along Z_p is constant off the point 0 of each coset of P
            ok = any(all(len(set(np.roll(A, sh, axis=0)[1:, y])) == 1 for y in range(A.shape[1])) for sh in range(p))
            sq = isqrt_exact(n)
            ok &= sq is not None and n <= 4 * nH and (p < 5 or (p - 4) * (n - nH) <= 3 * lam)
            tabad += not ok
        else:
            ts = [t for t in ts if t % q == (1 + q // p) % q]
            if not ts:
                continue
            tb += 1
            tbbad += not (p * (p - 1) * n <= (v // p) * (p * p - 1))
print("Prop non-cyclic complements: (a) sets in the hypotheses (with gcd(p-1,|H|) = 1)", ta, "violations", tabad,
      "| (b) sets", tb, "violations", tbbad)
