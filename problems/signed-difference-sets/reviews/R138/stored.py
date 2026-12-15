"""R138: recompute Section 7's counts over the stored sets (objects/), independently of data/existence/structure.tsv."""
import csv, re, math, sys
from pathlib import Path
ROOT = Path(__file__).resolve().parents[2]
rows = list(csv.DictReader(open(ROOT / "papers/P2/data/existence/methods.tsv", encoding="utf-8"), delimiter="\t"))
objs = sorted({r["object"] for r in rows if r["object"].startswith("O")}, key=lambda o: int(o[1:]))
print("objects:", len(objs))

def load(o):
    L = (ROOT / "objects" / f"{o}.txt").read_text().split("\n")
    head = L[0]
    dims = tuple(int(x) for x in re.findall(r"C(\d+)", head.split("(")[0]))
    v, k, lam = (int(x) for x in re.search(r"\((-?\d+),(-?\d+),(-?\d+)\)", head).groups())
    D = {}
    for line in L[1:]:
        p = line.split()
        if not p: continue
        x = tuple(int(a) for a in p[:-1]); assert len(x) == len(dims) and x not in D
        D[x] = {"+": 1, "-": -1}[p[-1]]
    return dims, v, k, lam, D

def auto_ok(D, dims, n, lam, v):
    # sum over pairs: count differences
    cnt = {}
    it = list(D.items())
    for x, c in it:
        for y, d in it:
            g = tuple((a - b) % m for a, b, m in zip(x, y, dims))
            cnt[g] = cnt.get(g, 0) + c * d
    z = tuple(0 for _ in dims)
    if cnt.get(z, 0) != n + lam: return False
    if lam != 0 and len(cnt) != v: return False
    return all(c == lam for g, c in cnt.items() if g != z)

def mults(D, dims, t):
    Dt = {tuple((t * a) % m for a, m in zip(x, dims)): c for x, c in D.items()}
    x0, c0 = next(iter(D.items()))
    res = []
    for y, cy in Dt.items():
        eps = cy * c0
        g = tuple((b - a) % m for a, b, m in zip(x0, y, dims))
        if all(Dt.get(tuple((a + b) % m for a, b, m in zip(x, g, dims)), 0) == eps * c for x, c in D.items()):
            res.append((eps, g))
    return res

def primes(n):
    n = abs(n); out = []; p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: out.append(n)
    return out

pop, fails, fmtfail = [], [], []
m1, m1id, jg, jr, jpar = [], [], 0, 0, 0
neglam = 0; s0 = 0
for o in objs:
    dims, v, k, lam, D = load(o)
    n = k - lam
    assert math.prod(dims) == v and len(D) == k and auto_ok(D, dims, n, lam, v), o
    s = sum(D.values()); e = math.lcm(*dims)
    neglam += lam < 0; s0 += s == 0
    ps = [p for p in primes(n) if v % p and p % e != 1 % e]
    if ps:
        pop.append(o)
        bad = [p for p in ps if not mults(D, dims, p)]
        if bad:
            fails.append((v, k, lam, dims, n, math.gcd(v, n), bad, o))
            if any(p > abs(lam) for p in bad): fmtfail.append((v, k, lam, dims, o))
    r = mults(D, dims, -1)
    if any(eps == 1 for eps, g in r):
        m1.append(o)
        if e <= 2: m1id.append(o)
        s1 = sum(d % 2 == 0 for d in dims)   # valid only if dims are listed as cyclic factors; 2-rank
        par = v % 2 == 0 and lam % 2 == 0 and s1 >= 2
        jpar += par
        m = math.isqrt(n)
        gf = m * m != n or math.gcd(v, k, lam) % m != 0
        rf = lam > 0 and 2 ** s1 < k / lam + 1
        jg += gf; jr += (rf and gf)
        if rf and not gf: print("  rank fails without gcd failing:", o)
        if not (0 < lam < k < v - 1): print("  outside 0<lam<k<v-1:", o, v, k, lam)
        # Prop 7.8 check
        assert m * m == n and all((v * D.get(x, 0) - s) % m == 0 for x in D) and (s % m == 0) and (v % m == 0), o
    elif r:
        print("  -1 multiplier only up to sign:", o, v, k, lam, r[:2])
print("lam<0:", neglam, " s=0:", s0)
print("exMultPop:", len(pop), " exMultFail:", len(fails))
for f in sorted(fails): print("  ", f)
print("coprime fails:", [f[:4] for f in sorted(fails) if f[5] == 1])
print("p > |lam| fails:", fmtfail)
print("exMinusOne:", len(m1), " identity:", len(m1id), " parity+noncyclic hold:", jpar, " gcd fails:", jg, " rank also fails:", jr)
