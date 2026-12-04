"""Independent recomputation of Angle C (Rule U) over the table (exploration)."""
import csv, re, math, json
from collections import Counter
from functools import lru_cache
ROOT = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets'
KEY = re.compile(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)')
def fac(x):
    f = {}; d = 2
    while d * d <= x:
        while x % d == 0: f[d] = f.get(d, 0) + 1; x //= d
        d += 1
    if x > 1: f[x] = f.get(x, 0) + 1
    return f
def sc(p, w):
    while w % p == 0: w //= p
    if w <= 2: return True
    y = 1; seen = set()
    while y not in seen:
        seen.add(y)
        if y == w - 1: return True
        y = y * p % w
    return False
def phi(d): return sum(1 for x in range(1, d + 1) if math.gcd(x, d) == 1)
def classes(cyc):  # cyc: list of prime-power cyclic orders of U; returns Counter size -> count
    U = math.prod(cyc)
    def ndiv(d): return math.prod(math.gcd(q, d) for q in cyc)  # #elements with order | d
    divs = [d for d in range(1, U + 1) if U % d == 0]
    exact = {}
    for d in divs:
        exact[d] = ndiv(d) - sum(exact[e] for e in divs if e < d and d % e == 0)
    out = Counter()
    for d in divs:
        if d > 1 and exact[d]: out[phi(d)] += exact[d] // phi(d)
    return out
def analyse(v, k, lam, grp, rule_u=True):
    n = k - lam
    if n <= 1: return None
    m = math.isqrt(n)
    if m * m != n or m % 2 == 0: return None
    s2 = k + lam * (v - 1); s = math.isqrt(s2)
    if s * s != s2: return None
    P = list(fac(m))
    if any(v % p for p in P): return None
    expG = math.lcm(*grp)
    if not all(sc(p, expG) for p in P): return None
    cyc = [p ** e for g in grp for p, e in fac(g).items() if p in P]
    U = math.prod(cyc); w = v // U
    cl = classes(cyc)
    sums = {0}
    for sz, c in cl.items(): sums = {a + j * sz for a in sums for j in range(c + 1) if a + j * sz <= U - 1}
    def ok_N(t):
        res = set()
        for N in sums:
            q = t * t + n * N
            if q % U: continue
            kc = q // U
            if kc > U or kc < abs(t) or (kc - t) % 2: continue
            z = U - kc
            if rule_u and ((z == 0 and N > 0) or (z > 0 and z * (N + z % 2) < U)): continue
            res.add(N)
        return res
    for d in (1, -1):
        if (s - d * m) % w: continue
        tau = (s - d * m) // w
        A, B = ok_N(tau), ok_N(tau + d * m)
        if not A and w > 1: continue
        reach = {0}
        for _ in range(w - 1): reach = {x + y for x in reach for y in A if x + y <= U - 1}
        if any(U - 1 - b in reach for b in B): return True
    return False
if __name__ == '__main__':
    tab = Counter(); killed = []
    for r in csv.DictReader(open(ROOT + '/instances.csv', encoding='utf-8')):
        mm = KEY.match(r['key']); v, k, lam = int(mm[1]), int(mm[2]), int(mm[3]); grp = [int(x) for x in mm[4].split(',')]
        a = analyse(v, k, lam, grp, False)
        if a is None: continue
        b = analyse(v, k, lam, grp, True)
        tag = 'parseval-dead' if not a else ('U-dead' if not b else 'alive')
        tab[(r['status'], tag)] += 1
        if tag == 'U-dead' and r['status'] != 'none': killed.append((r['id'], r['key'], r['status']))
    print(tab); print(killed)
