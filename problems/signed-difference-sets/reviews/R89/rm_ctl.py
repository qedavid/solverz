"""R5 refuter: RM's conclusion on every stored object: each t in M* (built from all Q with n1 > mu) is a multiplier,
and for T = Hall_{v'}(M*)<t> some translate is T-fixed. Also counts objects where M* exceeds M2's group."""
import math, itertools, glob, re, sys
from functools import reduce
from rm_groups import primes_of, strip, cyc, gen_closure, order
WT = sys.argv[1]
def load(fn):
    L = open(fn).read().split("\n"); h = L[0].split()
    ms = [int(x) for x in h[0][1:].split("xC")]; v, k, lam = map(int, h[1].strip("()").split(","))
    D = {}
    for l in L[1:]:
        p = l.split()
        if not p: continue
        D[tuple(int(x) % m for x, m in zip(p[:-1], ms))] = 1 if p[-1] == "+" else -1
    return ms, v, k, lam, D
def Mstar(v, k, lam, ms, s, coprime):
    n = k - lam; mu = v - 2 * s + lam; e = reduce(math.lcm, ms); pf = primes_of(n)
    U = [t for t in range(1, e + 1) if math.gcd(t, e) == 1]; un = set()
    for r in range(1, len(pf) + 1):
        for Q in itertools.combinations(sorted(pf), r):
            if coprime and any(v % q == 0 for q in Q): continue
            nQ = math.prod(q ** pf[q] for q in Q)
            if nQ // math.gcd(nQ, v) <= mu: continue
            un |= {t % e for t in U if all(strip(e, q) == 1 or t % strip(e, q) in cyc(q, strip(e, q)) for q in Q)}
    return (gen_closure(sorted(un), e) if un else {1 % e}), e
stats = dict(objs=0, valid=0, gcd=0, rm_nontriv=0, beyond_m2=0, mult_tests=0, mult_fail=0, fix_tests=0, fix_fail=0)
for fn in sorted(glob.glob(WT + "/objects/*.txt")):
    ms, v, k, lam, D = load(fn); stats["objs"] += 1
    els = list(itertools.product(*[range(m) for m in ms]))
    sub = lambda a, b: tuple((x - y) % m for x, y, m in zip(a, b, ms))
    add = lambda a, b: tuple((x + y) % m for x, y, m in zip(a, b, ms))
    if len(D) != k or math.prod(ms) != v: continue
    ok = all(sum(D[x] * D.get(sub(x, g), 0) for x in D) == (k if all(c == 0 for c in g) else lam) for g in els)
    if not ok: continue
    stats["valid"] += 1; n = k - lam
    if math.gcd(v, n) == 1: continue
    stats["gcd"] += 1
    s = sum(D.values())
    if s < 0: D = {x: -c for x, c in D.items()}; s = -s
    M, e = Mstar(v, k, lam, ms, s, False)
    if len(M) == 1: continue
    stats["rm_nontriv"] += 1
    M2, _ = Mstar(v, k, lam, ms, s, True)
    if len(M) > len(M2): stats["beyond_m2"] += 1; print("beyond M2:", fn.split("\\")[-1].split("/")[-1], ms, (v, k, lam), len(M), len(M2))
    Dset = frozenset(D.items())
    def translates_to(E):  # is E = [g]D for some g?
        x0 = next(iter(E)); 
        for y in D:
            g = sub(x0[0], y)
            if frozenset((add(x, g), c) for x, c in D.items()) == E: return True
        return False
    for t in M:
        stats["mult_tests"] += 1
        Et = frozenset((tuple(t * a % m for a, m in zip(x, ms)), c) for x, c in D.items())
        if not translates_to(Et): stats["mult_fail"] += 1; print("MULT FAIL", fn, t)
    hall = {t for t in M if math.gcd(order(t, e), v) == 1}
    for t in M:
        T = gen_closure(sorted(hall | {t}), e); stats["fix_tests"] += 1
        found = False
        for g in els:
            Dg = {add(x, g): c for x, c in D.items()}
            if all(Dg.get(tuple(u * a % m for a, m in zip(x, ms))) == c for u in T for x, c in Dg.items()): found = True; break
        if not found: stats["fix_fail"] += 1; print("FIX FAIL", fn, sorted(T))
print(stats)
