"""Independent check of C108: SDS property, parameters, and (non-)multipliers by brute force."""
import re, math, sys
from itertools import product
def factorint(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

ROOT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
L = ROOT + "/lean/SignedDifferenceSets/"

def masks(path, ns):
    txt = open(path, encoding="utf-8").read()
    blk = txt.split("namespace " + ns, 1)[1] if ns else txt
    p = int(re.search(r"def plus : ℕ := (0x[0-9a-f]+)", blk).group(1), 16)
    m = int(re.search(r"def minus : ℕ := (0x[0-9a-f]+)", blk).group(1), 16)
    return p, m

def ofmasks(p, m, i):
    return 1 if (p >> i) & 1 else (-1 if (m >> i) & 1 else 0)

class Grp:
    def __init__(self, mods):
        self.mods = mods
        self.elts = list(product(*[range(q) for q in mods]))
        self.v = math.prod(mods)
        self.exp = math.lcm(*mods)
    def idx(self, x):  # mixed radix, first factor most significant (Index.lean)
        i = 0
        for xi, q in zip(x, self.mods):
            i = i * q + xi
        return i
    def add(self, x, y): return tuple((a + b) % q for a, b, q in zip(x, y, self.mods))
    def sub(self, x, y): return tuple((a - b) % q for a, b, q in zip(x, y, self.mods))
    def mul(self, t, x): return tuple((t * a) % q for a, q in zip(x, self.mods))

def from_masks(G, p, m):
    return {x: ofmasks(p, m, G.idx(x)) for x in G.elts}

def from_object(G, path):
    lines = open(path).read().split("\n")[1:]
    D = {x: 0 for x in G.elts}
    for ln in lines:
        if not ln.strip(): continue
        *coords, s = ln.split()
        x = tuple(int(c) for c in coords)
        D[x] = 1 if s == "+" else -1
    return D

def is_sds(G, D, k, lam):
    if sum(1 for x in G.elts if D[x]) != k: return False
    supp = [x for x in G.elts if D[x]]
    for g in G.elts:
        if g == G.elts[0]: continue
        s = sum(D[x] * D[G.add(x, g)] for x in supp)
        if s != lam: return False
    return True

def mult_status(G, D, t):
    """Return list of (eps, g) with D(x) = eps*D(t x - g) for all x."""
    supp = [x for x in G.elts if D[x]]
    out = []
    for eps in (1, -1):
        for g in G.elts:
            if all(D[x] == eps * D[G.sub(G.mul(t, x), g)] for x in G.elts):
                out.append((eps, g))
    return out

def support_mult(G, D, t):
    S = {x for x in G.elts if D[x]}
    return [g for g in G.elts if {G.sub(G.mul(t, x), g) for x in S} == S]

def powers(p, e):
    s, y = set(), 1
    for _ in range(e + 1):
        s.add(y); y = y * p % e
    return s

def mcfarland(t, n, e):
    return all(t % e in powers(p, e) for p in factorint(n))

def second_mt(t, n, v, lam, e):
    """Divisors m of n, gcd(m,v)=1, m>lam, t = p^f mod e for every prime p | m."""
    ms = []
    for m in range(2, n + 1):
        if n % m == 0 and math.gcd(m, v) == 1 and m > lam and all(t % e in powers(p, e) for p in factorint(m)):
            ms.append(m)
    return ms

def report(name, G, D, k, lam, ts):
    v, n = G.v, k - lam
    print(f"== {name}: v={v} k={k} lam={lam} n={n}={factorint(n)} gcd(v,n)={math.gcd(v,n)} exp={G.exp} SDS={is_sds(G, D, k, lam)}")
    s = sum(D.values()); print("   sum D =", s, " s^2 == n + lam v:", s * s == n + lam * v)
    for t in ts:
        ms = mult_status(G, D, t)
        print(f"   t={t}: p|n {n % t == 0}, p not| v {math.gcd(t, v) == 1}, t>lam {t > lam}, multiplier(eps,g)={ms[:3]}, "
              f"support-translate={len(support_mult(G, D, t)) > 0}, McFarland={mcfarland(t, n, G.exp)}, secondMT m={second_mt(t, n, v, lam, G.exp)}")
    allm = [t for t in range(1, G.exp) if math.gcd(t, G.exp) == 1 and mult_status(G, D, t)]
    print("   all multipliers mod exp (up to sign):", allm)
    mc = [t for t in range(1, G.exp) if math.gcd(t, G.exp) == 1 and mcfarland(t, n, G.exp)] if math.gcd(v, n) == 1 else None
    print("   McFarland group M:", mc)

def main():
    G = Grp([217]); p, m = masks(L + "Answer/N11602.lean", "")
    D = from_masks(G, p, m); assert D == from_object(G, ROOT + "/objects/O63.txt"), "O63 mismatch"
    report("N11602 C217", G, D, 112, 12, [2, 5])
    G = Grp([285]); p, m = masks(L + "SetRows/Big/Part58.lean", "SignedDifferenceSets.SetRows.N21455")
    D = from_masks(G, p, m); assert D == from_object(G, ROOT + "/objects/O448.txt"), "O448 mismatch"
    report("N21455 C285", G, D, 213, 17, [2, 7])
    G = Grp([7, 49]); p, m = masks(L + "SetRows/Big/Part76.lean", "SignedDifferenceSets.SetRows.N31752")
    D = from_masks(G, p, m); assert D == from_object(G, ROOT + "/objects/O500.txt"), "O500 mismatch"
    report("N31752 C7xC49", G, D, 99, 1, [2])
    G = Grp([7, 13]); p, m = masks(L + "Multipliers/CW91.lean", "")
    D = from_masks(G, p, m)
    cw7 = {0: -1, 1: 1, 2: 1, 4: 1}; cw13 = {0: 1, 1: 1, 3: 1, 4: 1, 5: 1, 10: 1, 2: -1, 7: -1, 9: -1}
    assert all(D[x] == cw7.get(x[0], 0) * cw13.get(x[1], 0) for x in G.elts), "CW91 not the product"
    report("CW91 C7xC13", G, D, 36, 0, [2, 3])
    G7 = Grp([7]); D7 = {x: cw7.get(x[0], 0) for x in G7.elts}; report("CW7", G7, D7, 4, 0, [2])
    G13 = Grp([13]); D13 = {x: cw13.get(x[0], 0) for x in G13.elts}; report("CW13", G13, D13, 9, 0, [3])

main()
