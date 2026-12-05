# Referee recomputation of the Angle-1 kills: X2 as a MILP (scipy/HiGHS) per (t, choice of rigid options),
# solutions enumerated by no-good cuts and checked against C66 autocorrelations.
import sys, os, math, itertools, json, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
sys.path.insert(0, os.path.dirname(__file__))
from xcore import *

def build(Gr, t, M, F, quots, choice, gG, s, k, lam, n):
    orb_of = {}; orbs = []
    for x in F:
        if x in orb_of: continue
        o = sorted({Gr.mul(u, x) for u in M})
        for y in o: orb_of[y] = len(orbs)
        orbs.append(o)
    N = len(orbs)
    rows = []  # (coef dict over orbit idx, modulus, target)
    for (d, lab, gd), (b, eps, h0) in zip(quots, choice):
        if gd == 1: continue
        byc = {}
        for x in F:
            h = lab(x); byc.setdefault(h, {}); i = orb_of[x]; byc[h][i] = byc[h].get(i, 0) + 1
        for h, cf in byc.items(): rows.append((cf, gd, b + (eps * m_glob if h == h0 else 0)))
    if gG > 1: rows.append(({i: len(o) for i, o in enumerate(orbs)}, gG, s))
    return orbs, orb_of, rows

def solve(Gr, F, orbs, orb_of, rows, gG, s, k, lam, n, acheck, cap=3000):
    N = len(orbs); v = Gr.v
    nz = len(rows) + (1 if gG > 1 else 0)
    nv = 2 * N + nz
    A = []; lb = []; ub = []
    for j, (cf, g, tg) in enumerate(rows):
        a = np.zeros(nv)
        for i, c in cf.items(): a[i] += c; a[N + i] -= c
        if g == 0: lb.append(tg); ub.append(tg)
        else: a[2 * N + j] = -g; lb.append(tg); ub.append(tg)
        A.append(a)
    if gG > 1:
        a = np.zeros(nv)
        for i, o in enumerate(orbs): a[i] += len(o); a[N + i] += len(o)
        a[nv - 1] = -gG; A.append(a); lb.append(k); ub.append(k)
    for i in range(N):
        a = np.zeros(nv); a[i] = 1; a[N + i] = 1; A.append(a); lb.append(0); ub.append(1)
    q = v // len(F); R = n + lam * len(F)
    sig = [x for x in range(-len(F), len(F) + 1) if q == 1 or x * x * (q - 1) + (s - x) ** 2 <= R * (q - 1)]
    if not sig: return "infeasible-box", 0
    a = np.zeros(nv)
    for i, o in enumerate(orbs): a[i] += len(o); a[N + i] -= len(o)
    A.append(a); lb.append(min(sig)); ub.append(max(sig))
    lo = np.concatenate([np.zeros(2 * N), -1e6 * np.ones(nz)]); hi = np.concatenate([np.ones(2 * N), 1e6 * np.ones(nz)])
    integ = np.ones(nv)
    found = 0
    while True:
        res = milp(np.zeros(nv), integrality=integ, bounds=Bounds(lo, hi), constraints=LinearConstraint(np.array(A), lb, ub))
        if res.status == 2: return "infeasible", found
        if res.status != 0: return "error%d" % res.status, found
        x = np.round(res.x).astype(int)
        f = [int(x[i] - x[N + i]) for i in range(N)]
        sm = sum(f[i] * len(o) for i, o in enumerate(orbs))
        # exact re-check of linear constraints
        okx = (sm in sig) and all((sum(c * f[i] for i, c in cf.items()) - tg) % g == 0 if g else sum(c * f[i] for i, c in cf.items()) == tg for cf, g, tg in rows)
        okx = okx and (gG <= 1 or (sum(abs(f[i]) * len(o) for i, o in enumerate(orbs)) - k) % gG == 0)
        assert okx, "milp returned a non-solution"
        good = True
        if gG > 1 and acheck(len(F)):
            Fs = set(F)
            for g in F:
                if all(z == 0 for z in g): continue
                if (sum(f[orb_of[y]] * f[orb_of[Gr.add(y, g)]] for y in F) - lam) % gG: good = False; break
        if good: return "feasible", found
        found += 1
        if found >= cap: return "cap", found
        a = np.zeros(nv); ones = [j for j in range(2 * N) if x[j] == 1]
        for j in range(2 * N): a[j] = -1 if x[j] == 1 else 1
        A.append(a); lb.append(1 - len(ones)); ub.append(np.inf)

m_glob = None
def test_row(grp, k, lam, maximal_only=True, acheck=lambda nF: nF <= 64, only_t=None, verbose=False):
    global m_glob
    v = 1
    for o in grp: v *= o
    n = k - lam; m = math.isqrt(n); m_glob = m
    s = math.isqrt(n + lam * v); assert s * s == n + lam * v
    Gr = Grp(grp); e, M = mult_group(grp, m)
    ds = [d for d in range(2, e + 1) if e % d == 0 and all(self_conj(p, d) for p in primes(m))]
    if maximal_only: ds = [d for d in ds if not any(d2 != d and d2 % d == 0 for d2 in ds)]
    if len(M) <= 1 or not ds: return "nohandle", []
    base = []
    for d in ds:
        lab, opts, nH = rigid_options(Gr, M, d, m, s)
        if not opts: return "kill-norigid", [d]
        base.append((d, lab, opts))
    log = []
    for t in M:
        if t == 1 or (only_t and t not in only_t): continue
        F = [x for x in Gr.G if Gr.mul(t, x) == x]
        if len(F) == v: continue
        gG = orbit_gcd(Gr, t, Gr.G)
        quots = []
        for d, lab, opts in base:
            z = lab(tuple(0 for _ in grp)); K = [x for x in Gr.G if lab(x) == z]
            quots.append((d, lab, orbit_gcd(Gr, t, K)))
        verdict = "kill"; tried = 0
        for choice in itertools.product(*[b[2] for b in base]):
            orbs, orb_of, rows = build(Gr, t, M, F, quots, choice, gG, s, k, lam, n)
            r, cnt = solve(Gr, F, orbs, orb_of, rows, gG, s, k, lam, n, acheck)
            tried += 1
            if r == "feasible": verdict = "pass"; break
            if r == "cap" or r.startswith("error"): verdict = r; break
        log.append((t, len(F), gG, [(q[0], q[2]) for q in quots], tried, verdict))
        if verdict == "kill": return "kill", log
    return "nokill", log

if __name__ == "__main__":
    import csv
    want = sys.argv[1].split(",") if len(sys.argv) > 1 and sys.argv[1] != "all" else None
    for r in csv.DictReader(open("scratch/w19/fam/families.tsv", encoding="utf-8"), delimiter="\t"):
        if want and r["id"] not in want: continue
        t0 = time.time()
        res, log = test_row(json.loads(r["group"]), int(r["k"]), int(r["lam"]))
        print(r["id"], r["v"], r["k"], r["lam"], r["group"], res, log[-1] if log else log, "%.1fs" % (time.time() - t0), flush=True)
