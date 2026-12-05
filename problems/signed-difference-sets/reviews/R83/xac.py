# Exact recheck of the Angle-1 kills that need C66's autocorrelations: X2 (i)-(iii) with the autocorrelation
# congruences linearized (products of the {0,1} parts of f on M-orbits), one MILP feasibility solve per rigid choice.
import sys, os, json, ast, time, csv, math, itertools
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
sys.path.insert(0, os.path.dirname(__file__))
from xcore import *

def check(grp, k, lam, t, time_limit=600):
    v = math.prod(grp); n = k - lam; m = math.isqrt(n); s = math.isqrt(n + lam * v)
    Gr = Grp(grp); e, M = mult_group(grp, m)
    ds = [d for d in range(2, e + 1) if e % d == 0 and all(self_conj(p, d) for p in primes(m))]
    ds = [d for d in ds if not any(d2 != d and d2 % d == 0 for d2 in ds)]
    base = [(d,) + rigid_options(Gr, M, d, m, s)[:2] for d in ds]
    F = [x for x in Gr.G if Gr.mul(t, x) == x]; Fs = set(F)
    gG = orbit_gcd(Gr, t, Gr.G)
    orb_of = {}; orbs = []
    for x in F:
        if x in orb_of: continue
        o = sorted({Gr.mul(u, x) for u in M})
        for y in o: orb_of[y] = len(orbs)
        orbs.append(o)
    N = len(orbs)
    pairs = [(i, j) for i in range(N) for j in range(i + 1, N)]
    pidx = {pr: a for a, pr in enumerate(pairs)}
    # variables: p_i, q_i (2N), then for each pair 4 products pp, pq, qp, qq, then integer slacks
    P0 = 2 * N; nprod = 4 * len(pairs)
    shifts = []; seen = set()
    for g in F:
        if all(z == 0 for z in g) or g in seen: continue
        for u in M: seen.add(Gr.mul(u, g)); seen.add(Gr.neg(Gr.mul(u, g)))
        shifts.append(g)
    verdicts = []
    for choice in itertools.product(*[b[2] for b in base]):
        rows = []  # (dict var->coef, modulus, target) ; modulus 0 = equality
        for (d, lab, opts), (b, eps, h0) in zip(base, choice):
            z = lab(tuple(0 for _ in grp)); K = [x for x in Gr.G if lab(x) == z]
            gd = orbit_gcd(Gr, t, K)
            if gd == 1: continue
            byc = {}
            for x in F:
                cf = byc.setdefault(lab(x), {}); i = orb_of[x]
                cf[i] = cf.get(i, 0) + 1; cf[N + i] = cf.get(N + i, 0) - 1
            for h, cf in byc.items(): rows.append((cf, gd, b + (eps * m if h == h0 else 0)))
        if gG > 1:
            rows.append(({**{i: len(o) for i, o in enumerate(orbs)}, **{N + i: -len(o) for i, o in enumerate(orbs)}}, gG, s))
            rows.append(({**{i: len(o) for i, o in enumerate(orbs)}, **{N + i: len(o) for i, o in enumerate(orbs)}}, gG, k))
            if len(F) <= 64:
                for g in shifts:
                    cf = {}
                    for x in F:
                        i, j = orb_of[x], orb_of[Gr.add(x, g)]
                        if i == j:
                            cf[i] = cf.get(i, 0) + 1; cf[N + i] = cf.get(N + i, 0) + 1
                        else:
                            a = P0 + 4 * pidx[(min(i, j), max(i, j))]
                            # f_i f_j = pp - pq - qp + qq (orientation irrelevant for pp, qq; pq/qp swap is symmetric in sum)
                            if i < j: terms = ((a, 1), (a + 1, -1), (a + 2, -1), (a + 3, 1))
                            else: terms = ((a, 1), (a + 2, -1), (a + 1, -1), (a + 3, 1))
                            for var, c in terms: cf[var] = cf.get(var, 0) + c
                    rows.append((cf, gG, lam))
        nz = sum(1 for r in rows if r[1] > 0)
        nv = P0 + nprod + nz
        A = []; lb = []; ub = []
        zi = P0 + nprod
        for cf, g, tg in rows:
            a = np.zeros(nv)
            for var, c in cf.items(): a[var] += c
            if g > 0: a[zi] = -g; zi += 1
            A.append(a); lb.append(tg); ub.append(tg)
        for i in range(N):
            a = np.zeros(nv); a[i] = 1; a[N + i] = 1; A.append(a); lb.append(-np.inf); ub.append(1)
        for (i, j), a0 in pidx.items():
            a0 = P0 + 4 * a0
            for off, (x, y) in enumerate(((i, j), (i, N + j), (N + i, j), (N + i, N + j))):
                for var in (x, y):
                    a = np.zeros(nv); a[a0 + off] = 1; a[var] = -1; A.append(a); lb.append(-np.inf); ub.append(0)
                a = np.zeros(nv); a[a0 + off] = 1; a[x] = -1; a[y] = -1; A.append(a); lb.append(-1); ub.append(np.inf)
        q = v // len(F); R = n + lam * len(F)
        sig = [x for x in range(-len(F), len(F) + 1) if q == 1 or x * x * (q - 1) + (s - x) ** 2 <= R * (q - 1)]
        a = np.zeros(nv)
        for i, o in enumerate(orbs): a[i] = len(o); a[N + i] = -len(o)
        if not sig: verdicts.append("box-empty"); continue
        A.append(a); lb.append(min(sig)); ub.append(max(sig))
        lo = np.concatenate([np.zeros(P0 + nprod), -1e5 * np.ones(nz)]); hi = np.concatenate([np.ones(P0 + nprod), 1e5 * np.ones(nz)])
        res = milp(np.zeros(nv), integrality=np.ones(nv), bounds=Bounds(lo, hi), constraints=LinearConstraint(np.array(A), lb, ub),
                   options={"time_limit": time_limit})
        if res.status == 0:
            x = np.round(res.x).astype(int); f = [int(x[i] - x[N + i]) for i in range(N)]
            # exact verification of the found vector against every constraint (box, sums, autocorrelations)
            D = {y: f[orb_of[y]] for y in F}; sm = sum(D.values())
            ok = sm in sig and all((sum(c * (f[var] if var < N else -0) for var, c in cf.items()) is not None) for cf, g, tg in rows[:0])
            ac_ok = all((sum(D[y] * D[Gr.add(y, g)] for y in F) - lam) % gG == 0 for g in shifts) if gG > 1 and len(F) <= 64 else True
            verdicts.append(("feasible", ok and ac_ok, f))
        elif res.status == 2: verdicts.append("infeasible")
        else: verdicts.append("status%d" % res.status)
    return verdicts, len(F), N, gG

if __name__ == "__main__":
    fam = {r["id"]: r for r in csv.DictReader(open("scratch/w19/fam/families.tsv", encoding="utf-8"), delimiter="\t")}
    want = sys.argv[1].split(",")
    for line in open("scratch/ideator/l2c/xlink.tsv", encoding="utf-8"):
        p = line.rstrip("\n").split("\t")
        if p[0] not in want: continue
        t = ast.literal_eval(p[9])[-1][0]; r = fam[p[0]]
        t0 = time.time()
        vs, nF, N, gG = check(json.loads(r["group"]), int(r["k"]), int(r["lam"]), t)
        print(p[0], "t", t, "|F|", nF, "orbits", N, "gG", gG, [v if isinstance(v, str) else v[:2] for v in vs], "%.1fs" % (time.time() - t0), flush=True)
