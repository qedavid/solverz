"""Angle 3, independent: C50 (MF) at H = G enlarges C9's M; then orbit exhaust and C66 under M*.
Point-mass check in Lean's semantics (MultiplierPartial.trivGo): cycles of ONE generator t' of
M2, values in [-L, m], every completion with sum m and square sum m^2 has no negative entry."""
import sys, math, itertools, collections, json
import numpy as np
from common import load, factor, mgroup, gen_group, Grp, units

MMAX = 20

def generator(H, e):
    for t in sorted(H):
        if len(gen_group([t], e)) == len(H):
            return t
    return None

def cycles_sizes(G, t):
    seen, sizes = set(), []
    for i in range(G.v):
        if i in seen:
            continue
        j, c = i, 0
        while j not in seen:
            seen.add(j); j = G.mul(t, j); c += 1
        sizes.append(c)
    return sizes

def neg_completion_exists(sizes, m, L):
    """Is there x_c in [-L, m] per cycle, sum z x = m, sum z x^2 = m^2, some x < 0?"""
    T = m * m
    cnt = collections.Counter(sizes)
    use = []
    for z, c in cnt.items():
        if z <= T:
            use += [z] * min(c, T // z)
    A = np.zeros((2, 2 * T + 1, T + 1), dtype=bool)
    A[0, T, 0] = True
    for z in use:
        B = A.copy()
        for x in range(-L, m + 1):
            if x == 0 or z * x * x > T:
                continue
            ds, dq = z * x, z * x * x
            for f in (0, 1):
                f2 = 1 if (f or x < 0) else 0
                src = A[f]
                if ds >= 0:
                    B[f2, ds:, dq:] |= src[:2 * T + 1 - ds, :T + 1 - dq]
                else:
                    B[f2, :2 * T + 1 + ds, dq:] |= src[-ds:, :T + 1 - dq]
        A = B
    return bool(A[1, T + m, T])

def splits(n):
    f = factor(n); ps = sorted(f)
    for r in range(1, len(ps)):
        for sub in itertools.combinations(ps, r):
            n1 = math.prod(q ** f[q] for q in sub)
            yield n1, n // n1, list(sub), [q for q in ps if q not in sub]

def mstar(row, G=None):
    v, k, lam, n = row["v"], row["k"], row["lam"], row["n"]
    G = G or Grp(row["inv"])
    e = G.e
    s2 = k + lam * (v - 1)
    s = math.isqrt(s2)
    if s * s != s2 or s == 0:
        return None
    M = mgroup(list(factor(n)), e)
    gens = set(M)
    info = []
    for n1, m, p1, p2 in splits(n):
        M1 = mgroup(p1, e)
        if M1 <= M or m > MMAX:
            continue
        num = v - 2 * s + lam
        L = num // n1 if num >= 0 else 0   # v - 2s + lam < n1 (L + 1)
        assert num < n1 * (L + 1)
        M2 = mgroup(p2, e)
        t2 = generator(M2, e)
        ok = not neg_completion_exists(cycles_sizes(G, t2), m, min(L, m))
        info.append((n1, m, len(M1), L, t2, ok))
        if ok:
            gens |= M1
    star = gen_group(sorted(gens), e)
    return M, star, s, info

if __name__ == "__main__":
    rows = [r for r in load() if math.gcd(r["v"], r["n"]) == 1 and len(factor(r["n"])) >= 2
            and r["v"] <= 700 and r["fam"] != "X0"]
    print("rows:", len(rows))
    out = {}
    for r in rows:
        G = Grp(r["inv"])
        res = mstar(r, G)
        if res is None:
            continue
        M, star, s, info = res
        if len(star) > len(M):
            out[r["id"]] = dict(fam=r["fam"], v=r["v"], k=r["k"], lam=r["lam"], n=r["n"], inv=r["inv"],
                                M=len(M), Mstar=len(star), star=sorted(star), s=s, info=info)
            print(r["id"], r["fam"], r["v"], r["k"], r["lam"], r["n"], r["inv"], len(M), len(star), info, flush=True)
    json.dump(out, open("a3_mstar.json", "w"))
    print("gain rows:", len(out), collections.Counter(d["fam"] for d in out.values()))
