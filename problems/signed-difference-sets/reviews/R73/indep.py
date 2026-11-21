"""Refuter's independent re-implementation of the L2 ideator's rules F3 and F4 (prime step).
Bookkeeping by GLOBAL M-orbits of G (the ideator uses Stab_M(h)-orbits inside one fibre); weights and squares are
totals over an M-orbit of H, never multiplied by |orbit| afterwards.  Imports nothing from the ideator."""
import math, itertools

def primes_of(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: out.append(n)
    return out

def lcm_list(xs):
    e = 1
    for x in xs: e = e * x // math.gcd(e, x)
    return e

def cyc(q, e):
    """the cyclic subgroup <q> of (Z/e)^*"""
    s, x = set(), 1 % e
    while x not in s:
        s.add(x); x = x * q % e
    return s

def mult_M(m, e):
    gens = [cyc(q, e) for q in primes_of(m)]
    return [t for t in range(e) if math.gcd(t, e) == 1 and all(t in g for g in gens)] if e > 1 else [0]

def is_sc(q, d):
    if d <= 2: return True
    x = q % d
    for _ in range(2 * d):
        if x == d - 1: return True
        x = x * q % d
    return False

class Grp:
    def __init__(self, fac):
        self.fac = list(fac); self.e = lcm_list(fac)
        self.el = list(itertools.product(*[range(f) for f in fac]))
    def mul(self, x, t): return tuple(a * t % f for a, f in zip(x, self.fac))
    def add(self, x, y): return tuple((a + b) % f for a, b, f in zip(x, y, self.fac))
    def quo(self, d): return lambda x: tuple(a % math.gcd(f, d) for a, f in zip(x, self.fac))
    def qorder(self, d): return math.prod(math.gcd(f, d) for f in self.fac)
    def orbits(self, M):
        seen, out = set(), []
        for x in self.el:
            if x in seen: continue
            o = frozenset(self.mul(x, t) for t in M); seen |= o; out.append(o)
        return out

def sc_divisors(G, m):
    e = G.e
    return [d for d in range(1, e + 1) if e % d == 0 and all(is_sc(q, d) for q in primes_of(m))]

def orbit_of(points_orbits):
    idx = {}
    for i, o in enumerate(points_orbits):
        for p in o: idx[p] = i
    return idx

def check_F3(G, M, k, m, s, d, orbs=None):
    """True iff F3's data exist on H = G/dG (some eps, b, fixed h0, d_Omega with total weight k)."""
    orbs = orbs or G.orbits(M)
    pi = G.quo(d); W = G.qorder(d)
    # M-orbits of H as images of global orbits
    horbs = list({frozenset(pi(x) for x in o) for o in orbs})
    hidx = orbit_of(horbs)
    per = [[] for _ in horbs]
    for o in orbs:
        i = hidx[pi(next(iter(o)))]
        per[i].append((len(o), len(o) // len(horbs[i])))
        assert len(o) % len(horbs[i]) == 0
    tables = []
    for i, lst in enumerate(per):
        S = {(0, 0)}
        for size, a in lst:
            S = S | {(f + a, w + size) for f, w in S} | {(f - a, w + size) for f, w in S}
        tables.append(S)
    for eps in (1, -1):
        if (s - eps * m) % W: continue
        b = (s - eps * m) // W
        for i0, o in enumerate(horbs):
            if len(o) != 1: continue
            tot = {0}
            for i, S in enumerate(tables):
                tg = b + eps * m if i == i0 else b
                ws = {w for f, w in S if f == tg}
                tot = {t + w for t in tot for w in ws if t + w <= k}
                if not tot: break
            if k in tot: return True
    return False

def check_F4(G, M, k, lam, m, s, d, d2, orbs=None, cap=2_000_000):
    """True iff F4's data exist for H = G/dG, H' = G/d2G; None if a state table exceeds cap."""
    orbs = orbs or G.orbits(M)
    pi, pi2 = G.quo(d), G.quo(d2); W, W2 = G.qorder(d), G.qorder(d2)
    c2 = len(G.el) // W2; tsq = m * m + lam * c2
    h2orbs = list({frozenset(pi2(x) for x in o) for o in orbs}); h2idx = orbit_of(h2orbs)
    horbs = list({frozenset(pi(x) for x in o) for o in orbs}); hidx = orbit_of(horbs)
    # values Y' on each H'-orbit: (y, weight)
    per2 = [[] for _ in h2orbs]
    for o in orbs:
        j = h2idx[pi2(next(iter(o)))]
        assert len(o) % len(h2orbs[j]) == 0
        per2[j].append((len(o), len(o) // len(h2orbs[j])))
    ytab = []
    for j, lst in enumerate(per2):
        S = {(0, 0)}
        for size, a in lst:
            S = S | {(y + a, w + size) for y, w in S} | {(y - a, w + size) for y, w in S}
        ytab.append({(y, w) for y, w in S if abs(y) <= c2})
    # group H'-orbits under H-orbits
    under = [[] for _ in horbs]; up = {}
    for o in orbs:
        x = next(iter(o)); j = h2idx[pi2(x)]; i = hidx[pi(x)]
        assert up.get(j, i) == i
        up[j] = i
    for j, i in up.items():
        assert len(h2orbs[j]) % len(horbs[i]) == 0
        under[i].append(j)
    tables = []
    for i, js in enumerate(under):
        S = {(0, 0, 0)}
        for j in js:
            r = len(h2orbs[j]) // len(horbs[i]); sz2 = len(h2orbs[j])
            S = {(f + r * y, q + sz2 * y * y, w + wy) for f, q, w in S for y, wy in ytab[j] if q + sz2 * y * y <= tsq and w + wy <= k}
            if len(S) > cap: return None
        tables.append(S)
    for eps in (1, -1):
        if (s - eps * m) % W: continue
        b = (s - eps * m) // W
        for i0, o in enumerate(horbs):
            if len(o) != 1: continue
            tot = {(0, 0)}
            for i, S in enumerate(tables):
                tg = b + eps * m if i == i0 else b
                opts = {(q, w) for f, q, w in S if f == tg}
                tot = {(a + q, c + w) for a, c in tot for q, w in opts if a + q <= tsq and c + w <= k}
                if not tot: break
                if len(tot) > cap: return None
            if (tsq, k) in tot: return True
    return False

def row_params(v, k, lam):
    n = k - lam
    m = math.isqrt(n)
    s2 = n + lam * v; s = math.isqrt(s2) if s2 >= 0 else -1
    return n, m, (s if s >= 0 and s * s == s2 else None)
