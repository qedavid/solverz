import sys, math, itertools
sys.path.insert(0, "../mcfarland-m")
import mcf
from brute import m_ok, pf, ispow
from sets_crosscheck_loader import sets
from collections import Counter
mine, theirs = Counter(), Counter(); ex = []
for name, mods, v, k, lam, D in sets():
    n = k - lam
    if n <= 0 or v == 1 or math.gcd(v, n) != 1: continue
    e = math.lcm(*mods); vq = set(pf(v)); f = pf(n)
    for t in range(2, e):
        if math.gcd(t, v) != 1: continue
        goodp = [p for p in f if ispow(t, p, e)]
        a = any(m_ok(n // math.prod(p ** x for p, x in zip(goodp, xx)), vq) for xx in itertools.product(*[range(f[p] + 1) for p in goodp]))
        b = bool(mcf.admissible(v, n, mods, t, "M"))
        if a: mine[name] += 1
        if b: theirs[name] += 1
        if a != b and len(ex) < 8: ex.append((name, mods, n, t, a, b))
print(sum(mine.values()), sum(theirs.values()))
print([ (k, mine[k], theirs[k]) for k in set(mine) | set(theirs) if mine[k] != theirs[k]][:20])
print(ex)
