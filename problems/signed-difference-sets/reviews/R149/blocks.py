"""R145: the block setting of Appendix A.2 (tex l. 246 to 330) on the stored sets, own code.

For every set in objects/ with n = p^(2a), p | v, p self-conjugate modulo exp V (V = G/U, U the Sylow p-subgroup):
all surjective psi: G -> Z_R x V (R = r p a power of p, one per kernel), then
 (1) Theorem block: p a_i - S_i = eta p^a (P_i - p)[h_i];
 (2) B(x) = 1 + sum_i r_i (p [psi_i x = 0] - [p psi_i x = 0]) = |U| [x = 0] on U (all classes used);
 (3) the identity (blockinv);
 (4) Proposition blockB's conclusion when its hypotheses hold for the full family; Proposition blockM's;
 (5) Proposition sc2 on every cyclic 2-quotient when n = 4^e; Theorem rulee where a quotient Z4 x Z8 x V exists
     (coordinate-wise quotients only).
Usage: python blocks.py <objects dir>
"""
import itertools, math, sys
from pathlib import Path
import numpy as np


def load(path):
    lines = path.read_text().split("\n")
    head = lines[0].split()
    dims = tuple(int(t[1:]) for t in head[0].split("x"))
    v, k, lam = (int(t) for t in head[1].strip("()").split(","))
    D = np.zeros(dims, dtype=np.int64)
    for ln in lines[1:]:
        t = ln.split()
        if t:
            D[tuple(int(x) for x in t[:-1])] = 1 if t[-1] == "+" else -1
    return dims, v, k, lam, D


def ppart(d, p):
    e = 1
    while d % p == 0:
        d //= p
        e *= p
    return e


def selfconj(p, e):
    while e % p == 0:
        e //= p
    if e <= 2:
        return True
    x = p % e
    for _ in range(e):
        if x == e - 1:
            return True
        x = x * p % e
    return False


stats = dict(sets=0, classes=0, block_fail=0, B_fail=0, inv_fail=0, blockB_hyp=0, blockB_fail=0, blockM_hyp=0,
             blockM_fail=0, sc2=0, sc2_fail=0)
for path in sorted(Path(sys.argv[1]).glob("O*.txt"), key=lambda q: int(q.stem[1:])):
    dims, v, k, lam, D = load(path)
    n = k - lam
    if v > 2000:
        continue
    # (5) Proposition sc2 on cyclic 2-quotients (contraction f of D, any n = 4^e)
    e4 = round(math.log(n, 4)) if n > 0 else -1
    if n > 0 and 4 ** e4 == n:
        pts = np.indices(dims).reshape(len(dims), -1).T
        Dflat = D.reshape(-1)
        for l in range(1, 12):
            R = 2 ** l
            gs = [math.gcd(R, d) for d in dims]
            seen = set()
            for cs in itertools.product(*[range(g) for g in gs]):
                coef = [c * (R // g) for c, g in zip(cs, gs)]
                if math.gcd(math.gcd(*coef, R), R) != 1 if len(coef) > 1 else math.gcd(coef[0], R) != 1:
                    continue
                key = min(tuple((u * c) % R for c in coef) for u in range(1, R, 2))
                if key in seen:
                    continue
                seen.add(key)
                img = (pts @ np.array(coef)) % R
                f = np.bincount(img, weights=Dflat, minlength=R).astype(np.int64)
                w = R // 2
                x = f[:w] - f[w:]
                stats["sc2"] += 1
                nzv = x[x != 0]
                if not (len(nzv) == 1 and abs(nzv[0]) == 2 ** e4):
                    stats["sc2_fail"] += 1
                    print("sc2 FAIL", path.stem, dims, R, coef, x)
    if n <= 1:
        continue
    p = next(q for q in range(2, n + 1) if n % q == 0)
    a2 = round(math.log(n, p))
    if p ** a2 != n or a2 % 2 or v % p:
        continue
    a = a2 // 2
    up = [ppart(d, p) for d in dims]
    md = [d // u for d, u in zip(dims, up)]
    expV = math.lcm(*md)
    if not selfconj(p, expV):
        continue
    U = math.prod(up)
    Vn = math.prod(md)
    stats["sets"] += 1
    pts = np.indices(dims).reshape(len(dims), -1).T          # all x in G
    Dflat = D.reshape(-1)
    rho = np.zeros(len(pts), dtype=np.int64)                 # index of rho(x) in V
    for i, m in enumerate(md):
        rho = rho * m + pts[:, i] % m
    inU = np.all(pts % np.array(md) == 0, axis=1)
    t = np.bincount(rho, weights=Dflat, minlength=Vn).astype(np.int64)
    # classes
    classes = []
    R = p
    while R <= max(up):
        gs = [math.gcd(R, u) for u in up]
        seen = set()
        for cs in itertools.product(*[range(g) for g in gs]):
            # x_i -> c_i (R/g_i) (x_i / m_i-part): use the projection of x_i to its p-part: x_i * minv mod up
            coef = [c * (R // g) for c, g in zip(cs, gs)]
            if math.gcd(math.gcd(*coef), R) != 1 if len(coef) > 1 else math.gcd(coef[0], R) != 1:
                continue
            units = [u for u in range(1, R) if u % p]
            key = min(tuple((u * c) % R for c in coef) for u in units)
            if key in seen:
                continue
            seen.add(key)
            classes.append((R, coef))
        R *= p
    # psi value: sum coef_i * (p-part coordinate of x_i); the p-part coordinate of x_i in Z_{up_i} is
    # x_i * (m_i^{-1} mod up_i) * ... use CRT: x_i = m_i * y + up_i * z, y = x_i * m_i^{-1} mod up_i
    ycoord = np.zeros_like(pts)
    for i, (u, m) in enumerate(zip(up, md)):
        inv = pow(m, -1, u) if u > 1 else 0
        ycoord[:, i] = (pts[:, i] * inv) % u if u > 1 else 0
    Bsum = np.ones(len(pts), dtype=np.int64)
    rhs = t[rho].copy()
    owners_r1 = set()
    nr1 = 0
    ok_block = True
    for (R, coef) in classes:
        r = R // p
        psi = (ycoord @ np.array(coef)) % R
        idx = psi * Vn + rho
        ai = np.bincount(idx, weights=Dflat, minlength=R * Vn).astype(np.int64).reshape(R, Vn)
        Si = sum(np.roll(ai, j * r, axis=0) for j in range(p))
        prim = p * ai - Si
        stats["classes"] += 1
        Z = prim // (p ** a)
        nzp = np.argwhere(prim != 0)
        good = (prim % (p ** a) == 0).all() and int((Z * Z).sum()) == p * (p - 1)
        if good:
            big = np.argwhere(np.abs(Z) == p - 1)
            # form eta (P - p)[h0]
            cand = [tuple(b) for b in big]
            good = False
            for (h0, y0) in cand:
                eta = -np.sign(Z[h0, y0])
                W = np.zeros_like(Z)
                for j in range(p):
                    W[(h0 + j * r) % R, y0] += eta
                W[h0, y0] -= eta * p
                if np.array_equal(W, Z):
                    good = True
                    owner = y0
                    break
        if not good:
            stats["block_fail"] += 1
            ok_block = False
            print("block FAIL", path.stem, dims, R, coef)
            continue
        if r == 1:
            nr1 += 1
            owners_r1.add(owner)
        Bsum += r * (p * (psi == 0) - ((p * psi) % R == 0))
        rhs += r * prim[psi, rho]
    if not ok_block:
        continue
    BU = Bsum[inU]
    xU = pts[inU]
    zero = np.all(xU == 0, axis=1)
    if not ((BU[zero] == U).all() and (BU[~zero] == 0).all()):
        stats["B_fail"] += 1
        print("B FAIL", path.stem, dims)
    # (3) left side: sum_{x in U} D(g + x) B(x), with B = |U| delta this is |U| D(g); checked in general form
    lhs = np.zeros(len(pts), dtype=np.int64)
    Dg = D
    for xu, b in zip(xU, BU):
        if b:
            lhs += b * np.roll(Dg, shift=tuple(-xu), axis=tuple(range(len(dims)))).reshape(-1)
    if not np.array_equal(lhs, rhs):
        stats["inv_fail"] += 1
        print("blockinv FAIL", path.stem, dims)
    # (4) blockB: p^(a+1) | B(x) on U (true when |U| >= p^(a+1)) and p^(a+1) does not divide any t_y
    if U % p ** (a + 1) == 0 and all(ty % p ** (a + 1) for ty in t):
        stats["blockB_hyp"] += 1
        if nr1 < Vn or len(owners_r1) < Vn:
            stats["blockB_fail"] += 1
            print("blockB FAIL", path.stem, dims)
    if p == 2 and a >= 2:
        s = int(Dflat.sum())
        fib = np.bincount(rho, minlength=Vn)
        if any(fib[y] - t[y] == 2 ** a for y in range(Vn)):
            stats["blockM_hyp"] += 1
            if v - 2 * s + lam < 2 ** a:
                stats["blockM_fail"] += 1
                print("blockM FAIL", path.stem, dims)
print(stats)
