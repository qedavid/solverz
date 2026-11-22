# Exact integer DFS for the kills with more than 14 orbits (third, independent solver): per rigid choice, search
# f in {-1,0,1}^orbits with interval/residue pruning on (i) and C66 sum/weight, box and autocorrelations at the leaves.
import sys, os, json, ast, csv, math, itertools, time
sys.path.insert(0, os.path.dirname(__file__))
from xcore import *
sys.setrecursionlimit(10000)

def run(grp, k, lam, t, nodecap=5 * 10**7):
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
    N = len(orbs); size = [len(o) for o in orbs]
    shifts = [g for g in F if any(g)] if gG > 1 and len(F) <= 64 else []
    pairs = {g: [(orb_of[x], orb_of[Gr.add(x, g)]) for x in F] for g in shifts}
    qd = v // len(F); R = n + lam * len(F)
    results = []; nodes = [0]
    for choice in itertools.product(*[b[2] for b in base]):
        cons = []  # (coef list over orbits, modulus, target)
        for (d, lab, opts), (b, eps, h0) in zip(base, choice):
            z = lab(tuple(0 for _ in grp)); K = [x for x in Gr.G if lab(x) == z]
            gd = orbit_gcd(Gr, t, K)
            if gd == 1: continue
            byc = {}
            for x in F: byc.setdefault(lab(x), [0] * N)[orb_of[x]] += 1
            for h, cf in byc.items(): cons.append((cf, gd, b + (eps * m if h == h0 else 0)))
        if gG > 1: cons.append((size[:], gG, s))
        # order: orbits by number of constraints touching them, then suffix capacities
        order = sorted(range(N), key=lambda i: -sum(1 for cf, _, _ in cons if cf[i]))
        rem = [[sum(cf[order[j]] for j in range(p, N)) for p in range(N + 1)] for cf, _, _ in cons]
        f = [0] * N; acc = [0] * len(cons); found = [None]
        def feasible(ci, p):
            cf, g, tg = cons[ci]; r = rem[ci][p]; need = tg - acc[ci]
            if g == 0: return -r <= need <= r
            if r == 0: return need % g == 0
            if 2 * r + 1 >= g: return True
            lo = need - r
            return (lo + (-lo) % g) <= need + r
        def leaf():
            sm = sum(f[i] * size[i] for i in range(N)); wt = sum(abs(f[i]) * size[i] for i in range(N))
            if qd > 1 and sm * sm * (qd - 1) + (s - sm) ** 2 > R * (qd - 1): return False
            if gG > 1 and (wt - k) % gG: return False
            for g in shifts:
                if (sum(f[a] * f[b] for a, b in pairs[g]) - lam) % gG: return False
            return True
        def go(p):
            nodes[0] += 1
            if nodes[0] > nodecap: raise OverflowError
            if p == N: return leaf()
            i = order[p]
            for z in (0, 1, -1):
                f[i] = z
                for ci, (cf, g, tg) in enumerate(cons): acc[ci] += z * cf[i]
                ok = all(feasible(ci, p + 1) for ci in range(len(cons)))
                if ok and go(p + 1): return True
                for ci, (cf, g, tg) in enumerate(cons): acc[ci] -= z * cf[i]
            f[i] = 0
            return False
        try: results.append("feasible" if go(0) else "infeasible")
        except OverflowError: results.append("cap"); nodes[0] = 0
    return results, N, nodes[0]

if __name__ == "__main__":
    fam = {r["id"]: r for r in csv.DictReader(open("scratch/w19/fam/families.tsv", encoding="utf-8"), delimiter="\t")}
    want = sys.argv[1].split(",")
    for line in open("scratch/ideator/l2c/xlink.tsv", encoding="utf-8"):
        p = line.rstrip("\n").split("\t")
        if p[0] not in want: continue
        t = ast.literal_eval(p[9])[-1][0]; r = fam[p[0]]
        t0 = time.time()
        res, N, nodes = run(json.loads(r["group"]), int(r["k"]), int(r["lam"]), t)
        print(p[0], "t", t, "orbits", N, res, "nodes", nodes, "%.1fs" % (time.time() - t0), flush=True)
