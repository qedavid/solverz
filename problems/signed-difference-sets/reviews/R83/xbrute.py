# Exact brute force (integer numpy) of X2 at the named t, for kills with at most 14 M-orbits on F_t: every f in {-1,0,1}^N.
import sys, os, json, ast, csv, math, itertools, time
import numpy as np
sys.path.insert(0, os.path.dirname(__file__))
from xcore import *

def brute(grp, k, lam, t, chunk=1 << 20):
    v = math.prod(grp); n = k - lam; m = math.isqrt(n); s = math.isqrt(n + lam * v)
    Gr = Grp(grp); e, M = mult_group(grp, m)
    ds = [d for d in range(2, e + 1) if e % d == 0 and all(self_conj(p, d) for p in primes(m))]
    ds = [d for d in ds if not any(d2 != d and d2 % d == 0 for d2 in ds)]
    base = [(d,) + rigid_options(Gr, M, d, m, s)[:2] for d in ds]
    F = [x for x in Gr.G if Gr.mul(t, x) == x]
    gG = orbit_gcd(Gr, t, Gr.G)
    orb_of = {}; orbs = []
    for x in F:
        if x in orb_of: continue
        o = sorted({Gr.mul(u, x) for u in M})
        for y in o: orb_of[y] = len(orbs)
        orbs.append(o)
    N = len(orbs)
    if N > 14: return None, N
    size = np.array([len(o) for o in orbs], dtype=np.int64)
    Ng = []
    if gG > 1 and len(F) <= 64:
        for g in F:
            if all(z == 0 for z in g): continue
            A = np.zeros((N, N), dtype=np.int64)
            for x in F: A[orb_of[x], orb_of[Gr.add(x, g)]] += 1
            Ng.append(A)
    qd = v // len(F); R = n + lam * len(F)
    survivors = 0
    for choice in itertools.product(*[b[2] for b in base]):
        cons = []
        for (d, lab, opts), (b, eps, h0) in zip(base, choice):
            z = lab(tuple(0 for _ in grp)); K = [x for x in Gr.G if lab(x) == z]
            gd = orbit_gcd(Gr, t, K)
            if gd == 1: continue
            byc = {}
            for x in F: byc.setdefault(lab(x), np.zeros(N, dtype=np.int64))[orb_of[x]] += 1
            for h, cnt in byc.items(): cons.append((cnt, gd, b + (eps * m if h == h0 else 0)))
        for start in range(0, 3 ** N, chunk):
            idx = np.arange(start, min(start + chunk, 3 ** N), dtype=np.int64)
            f = np.empty((len(idx), N), dtype=np.int64)
            for i in range(N): f[:, i] = (idx // 3 ** i) % 3 - 1
            ok = np.ones(len(idx), dtype=bool)
            for cnt, g, tg in cons:
                val = f @ cnt
                ok &= (val == tg) if g == 0 else ((val - tg) % g == 0)
            sm = f @ size; wt = np.abs(f) @ size
            if qd > 1: ok &= sm * sm * (qd - 1) + (s - sm) ** 2 <= R * (qd - 1)
            if gG > 1:
                ok &= (sm - s) % gG == 0; ok &= (wt - k) % gG == 0
                for A in Ng:
                    if not ok.any(): break
                    ok &= ((((f @ A) * f).sum(axis=1)) - lam) % gG == 0
            survivors += int(ok.sum())
    return survivors, N

if __name__ == "__main__":
    fam = {r["id"]: r for r in csv.DictReader(open("scratch/w19/fam/families.tsv", encoding="utf-8"), delimiter="\t")}
    for line in open("scratch/ideator/l2c/xlink.tsv", encoding="utf-8"):
        p = line.rstrip("\n").split("\t")
        if p[7] != "kill": continue
        t = ast.literal_eval(p[9])[-1][0]; r = fam[p[0]]
        t0 = time.time()
        sv, N = brute(json.loads(r["group"]), int(r["k"]), int(r["lam"]), t)
        print(p[0], "t", t, "orbits", N, "survivors", "skipped (N > 14)" if sv is None else sv, "%.1fs" % (time.time() - t0), flush=True)
