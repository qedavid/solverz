"""Angle 3, independent: orbit exhaust and C66 under M* (from a3_mstar.json), also under M.
Exhaust: orbit-constant {0,+-1} D, weight k, autocorrelation lam at every orbit representative
g != 0 via orbit pair counts. C66: t in grp, F = Fix(t), m_t = gcd of <t>-cycle lengths off F."""
import sys, json, math, itertools, collections
import numpy as np
from common import Grp, factor, mgroup

ECAP, RCAP, SUPCAP = 15, 12, 200000

def exhaust(G, grp, k, lam):
    orbs = G.orbits(grp)
    R = len(orbs)
    if R > ECAP:
        return None, R
    lab = [0] * G.v
    for i, o in enumerate(orbs):
        for x in o:
            lab[x] = i
    sizes = [len(o) for o in orbs]
    reps = [o[0] for o in orbs if 0 not in o]   # index 0 is the zero tuple
    C = np.zeros((len(reps), R, R), dtype=np.int64)
    for r, g in enumerate(reps):
        for x in range(G.v):
            C[r, lab[x], lab[G.add(x, g)]] += 1
    found = 0; supports = 0
    # supports: subsets with size sum k
    def subsets(i, rem, cur):
        if rem == 0:
            yield list(cur); return
        if i == R or rem < 0:
            return
        cur.append(i); yield from subsets(i + 1, rem - sizes[i], cur); cur.pop()
        yield from subsets(i + 1, rem, cur)
    for S in subsets(0, k, []):
        supports += 1
        if supports > SUPCAP:
            return "cap", R
        b = len(S)
        signs = np.array(list(itertools.product((1, -1), repeat=b - 1)), dtype=np.int64).reshape(2 ** (b - 1), b - 1)
        V = np.zeros((2 ** (b - 1), R), dtype=np.int64)
        V[:, S[0]] = 1
        if b > 1:
            V[:, S[1:]] = signs
        ac = np.einsum('ni,rij,nj->nr', V, C, V)
        found += int(np.all(ac == lam, axis=1).sum())
    return found, R

def c66(G, grp, k, lam, s):
    for t in sorted(grp):
        if t == 1 % G.e:
            continue
        img = [G.mul(t, i) for i in range(G.v)]
        F = [i for i in range(G.v) if img[i] == i]
        if len(F) == G.v:
            continue
        Fs = set(F); seen = set(); mt = 0
        for i in range(G.v):
            if i in Fs or i in seen:
                continue
            j, c = i, 0
            while j not in seen:
                seen.add(j); j = img[j]; c += 1
            mt = math.gcd(mt, c)
        if mt <= 1:
            continue
        cls = []; lab = {}
        for x in F:
            if x in lab:
                continue
            o = sorted({G.mul(u, x) for u in grp})
            for y in o:
                lab[y] = len(cls)
            cls.append(o)
        R = len(cls)
        if R > RCAP:
            continue
        sizes = np.array([len(c) for c in cls])
        gF = [x for x in F if x != 0]
        P = np.zeros((len(gF), R, R), dtype=np.int64)
        for r, g in enumerate(gF):
            for x in F:
                P[r, lab[x], lab[G.add(x, g)]] += 1
        V = np.array(list(itertools.product((0, 1, -1), repeat=R)), dtype=np.int64)
        w = (V != 0).astype(np.int64) @ sizes
        sm = V @ sizes
        ok = ((w - k) % mt == 0) & (((sm - s) % mt == 0) | ((sm + s) % mt == 0))
        V = V[ok]
        if len(V):
            ac = np.einsum('ni,rij,nj->nr', V, P, V) if len(gF) else np.zeros((len(V), 0), dtype=np.int64)
            ok2 = np.all((ac - lam) % mt == 0, axis=1)
            if ok2.any():
                continue
        return (t, mt, R)
    return None

if __name__ == "__main__":
    D = json.load(open("a3_mstar.json"))
    ids = sys.argv[1:] or list(D)
    for rid in ids:
        d = D[rid]
        G = Grp(d["inv"])
        star = frozenset(d["star"])
        M = mgroup(list(factor(d["n"])), G.e)
        ex = exhaust(G, star, d["k"], d["lam"])
        c_star = c66(G, star, d["k"], d["lam"], d["s"])
        c_M = c66(G, M, d["k"], d["lam"], d["s"])
        exM = exhaust(G, M, d["k"], d["lam"])
        print(rid, d["fam"], d["v"], d["k"], d["lam"], "M*=%d" % d["Mstar"], "exhaust*", ex, "c66*", c_star,
              "| M=%d" % d["M"], "exhaustM", exM, "c66M", c_M, flush=True)
