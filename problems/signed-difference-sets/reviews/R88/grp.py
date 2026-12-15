"""Refuter R4Q: own group helpers (independent of round4/b-index-q/lib.py)."""
import csv, math, re
import numpy as np

WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
R4 = r"F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/parallel/round4"

def parse(key):
    m = re.fullmatch(r"SDS\((\d+),(\d+),(-?\d+),\[([\d, ]+)\]\)", key)
    return int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]

def rows():
    with open(WT + "/instances.csv", encoding="utf-8") as f:
        return list(csv.DictReader(f))

def primes_of(n):
    n, out, d = abs(n), [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def mults(e, n):
    """C9 group mod e: units t with t = p^f mod e for every prime p | n (n prime to e). n = +-1: all units."""
    U = [t for t in range(e) if math.gcd(t, e) == 1] if e > 1 else [0]
    S = set(U)
    for p in primes_of(n):
        pw, t = set(), 1 % e
        while t not in pw:
            pw.add(t); t = t * p % e
        S &= pw
    return sorted(S)

class G:
    def __init__(self, ds):
        self.ds = np.array(ds, dtype=np.int64); self.v = int(np.prod(ds)); self.e = math.lcm(*ds)
        r = len(ds); rad = np.ones(r, dtype=np.int64)
        for i in range(r - 2, -1, -1): rad[i] = rad[i + 1] * ds[i + 1]
        self.rad = rad
        idx = np.arange(self.v)
        self.X = (idx[:, None] // rad[None, :]) % self.ds[None, :]
    def index(self, X):
        return (X % self.ds) @ self.rad
    def orbit_rep(self, M):
        rep = np.arange(self.v)
        for t in M:
            rep = np.minimum(rep, self.index(self.X * t))
        return rep
    def order(self, i):
        x = self.X[i]
        return math.lcm(*[int(d // math.gcd(int(a), int(d))) for a, d in zip(x, self.ds)]) if len(x) else 1
    def cyclic_subgroups(self, orders):
        """Distinct cyclic subgroups whose order is in `orders`: list of (generator index, element index array)."""
        seen, out = set(), []
        for i in range(self.v):
            o = self.order(i)
            if o not in orders: continue
            el = self.index(np.arange(o)[:, None] * self.X[i][None, :])
            key = tuple(sorted(el.tolist()))
            if key in seen: continue
            seen.add(key); out.append((i, el))
        return out
    def coset_rep(self, Pel):
        rep = np.full(self.v, self.v)
        for p in Pel:
            rep = np.minimum(rep, self.index(self.X + self.X[p]))
        return rep

def delta(sizes):
    m = sum(sizes); reach = 1
    for s in sizes: reach |= reach << s
    return min(abs(m - 2 * j) for j in range(m + 1) if reach >> j & 1)

def classes(g, M, Pel):
    """Per coset of P: list of class sizes (classes = M-orbit cap P-coset)."""
    orb = g.orbit_rep(M); cos = g.coset_rep(Pel)
    d = {}
    for c, o in zip(cos.tolist(), orb.tolist()):
        d.setdefault(c, {}).setdefault(o, 0); d[c][o] += 1
    return {c: sorted(v.values()) for c, v in d.items()}, orb, cos

def l0(v, k, lam, ds, orders=None):
    """Smallest-slack L0 test over cyclic P of prime(-power) order; returns (kill, best info)."""
    n = k - lam
    if n == 0 or math.gcd(v, abs(n)) != 1: return None
    g = G(ds); M = mults(g.e, n)
    if orders is None:
        orders = set()
        for q in primes_of(v):
            a = q
            while v % a == 0: orders.add(a); a *= q
    best = None
    for gi, Pel in g.cyclic_subgroups(orders):
        m = len(Pel); cl, _, _ = classes(g, M, Pel)
        B = sum(m * m - delta(s) ** 2 for s in cl.values())
        need = (m - 1) * n
        info = (need - B, m, g.X[gi].tolist(), need, B)
        if best is None or info[0] > best[0]: best = info
    return best
