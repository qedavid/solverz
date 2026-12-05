# Positive control for X1-X3 on real sets: every stored object with n = k - lam a square >= 4 and gcd(v, n) = 1.
# For the M-fixed translate (sum +s): rigid image on every self-conjugate G/dG with M-fixed centre (C54 + C9),
# X1 residues for every t in M, d and coset, C66 sum/weight/autocorrelations, the box (iii). Any failure is printed.
import sys, os, glob, math, re, itertools
sys.path.insert(0, os.path.dirname(__file__))
from xcore import *

def load(fn):
    L = open(fn).read().split("\n")
    mm = re.match(r"(\S+) \((\d+),(\d+),(-?\d+)\)", L[0])
    grp = [int(x[1:]) for x in mm.group(1).split("x")]
    v, k, lam = int(mm.group(2)), int(mm.group(3)), int(mm.group(4))
    D = {}
    for ln in L[1:]:
        p = ln.split()
        if len(p) < 2: continue
        D[tuple(int(x) for x in p[:-1])] = 1 if p[-1] == "+" else -1
    return grp, v, k, lam, D

def main(vmax):
    tested = 0; fails = 0; stats = []
    for fn in sorted(glob.glob(os.path.join(os.path.dirname(__file__), "../../../objects/O*.txt"))):
        grp, v, k, lam, Dd = load(fn)
        n = k - lam; m = math.isqrt(n)
        if n < 4 or m * m != n or math.gcd(v, n) != 1 or v > vmax: continue
        s2 = n + lam * v; s = math.isqrt(s2); assert s * s == s2
        Gr = Grp(grp); e, M = mult_group(grp, m)
        D = {x: Dd.get(x, 0) for x in Gr.G}
        assert sum(abs(z) for z in D.values()) == k
        tot = sum(D.values()); sg = 1 if tot == s else -1; assert tot * sg == s
        # find a translate fixed by all of M
        good = None
        for a in Gr.G:
            Da = {x: sg * D[Gr.add(x, a)] for x in Gr.G}
            if all(Da[Gr.mul(t, x)] == Da[x] for t in M for x in Gr.G): good = Da; break
        tested += 1
        if good is None: print(fn, "NO M-FIXED TRANSLATE", grp, (v, k, lam), "M", M); fails += 1; continue
        D = good
        ds = [d for d in range(2, e + 1) if e % d == 0 and all(self_conj(p, d) for p in primes(m))]
        nchk = 0
        for d in ds:
            lab, opts, nH = rigid_options(Gr, M, d, m, s)
            Y = {}
            for x in Gr.G: Y[lab(x)] = Y.get(lab(x), 0) + D[x]
            ok = any(all(Y[h] == b + (eps * m if h == h0 else 0) for h in Y) for b, eps, h0 in opts)
            if not ok: print(fn, "RIGID FAIL d", d, Y, opts[:3]); fails += 1
        for t in M:
            if t == 1: continue
            F = [x for x in Gr.G if Gr.mul(t, x) == x]
            if len(F) == v: continue
            gG = orbit_gcd(Gr, t, Gr.G)
            sF = sum(D[x] for x in F); wF = sum(abs(D[x]) for x in F)
            if gG > 1 and ((sF - s) % gG or (wF - k) % gG): print(fn, "C66 sum/weight fail t", t); fails += 1
            if gG > 1:
                for g in F:
                    if all(z == 0 for z in g): continue
                    if (sum(D[x] * D[Gr.add(x, g)] for x in F) - lam) % gG: print(fn, "C66 autocorr fail", t, g); fails += 1
            q = v // len(F)
            if q > 1 and sF * sF * (q - 1) + (s - sF) ** 2 > (n + lam * len(F)) * (q - 1): print(fn, "BOX fail", t); fails += 1
            for d in ds:
                lab, opts, nH = rigid_options(Gr, M, d, m, s)
                K = [x for x in Gr.G if lab(x) == lab(tuple(0 for _ in grp))]
                gd = orbit_gcd(Gr, t, K)
                Y = {}
                for x in Gr.G: Y[lab(x)] = Y.get(lab(x), 0) + D[x]
                byc = {}
                for x in F: byc[lab(x)] = byc.get(lab(x), 0) + D[x]
                for h, sm in byc.items():
                    nchk += 1
                    if gd == 0 and sm != Y[h]: print(fn, "X1 exact fail", t, d, h); fails += 1
                    if gd > 1 and (sm - Y[h]) % gd: print(fn, "X1 fail", t, d, h, sm, Y[h], gd); fails += 1
        stats.append((os.path.basename(fn), grp, (v, k, lam), len(M), len(ds), nchk))
    for st in stats: print(*st)
    print("objects tested", tested, "failures", fails)

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 600)
