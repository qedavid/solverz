"""Independent helpers for the xfam review (no import from the ideators' scripts)."""
import csv, re, math, itertools
from pathlib import Path
PROB = Path(__file__).resolve().parents[3]

def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f

def parse_key(key):
    mm = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]*)\]\)", key)
    return int(mm[1]), int(mm[2]), int(mm[3]), [int(x) for x in mm[4].split(",")]

def load(statuses=("open",)):
    fam = {}
    p = PROB / "scratch/w19/fam/families.tsv"
    if p.exists():
        for r in csv.DictReader(open(p, encoding="utf-8"), delimiter="\t"):
            fam[r["id"]] = r["family"]
    rows = []
    for r in csv.DictReader(open(PROB / "instances.csv", encoding="utf-8", newline="")):
        if r["status"] not in statuses:
            continue
        v, k, lam, inv = parse_key(r["key"])
        rows.append(dict(id=r["id"], v=v, k=k, lam=lam, n=k - lam, inv=inv, status=r["status"],
                         fam=fam.get(r["id"], "UND")))
    return rows

def cyc(q, e):
    """<q> in (Z/e)^* as a frozenset (e >= 1)."""
    s, x = set(), 1 % e
    while x not in s:
        s.add(x); x = x * q % e
    return frozenset(s)

def units(e):
    return frozenset(t for t in range(e) if math.gcd(t, e) == 1) if e > 1 else frozenset({0})

def gen_group(gens, e):
    S = {1 % e}
    frontier = [1 % e]
    while frontier:
        a = frontier.pop()
        for g in gens:
            b = a * g % e
            if b not in S:
                S.add(b); frontier.append(b)
    return frozenset(S)

def mgroup(primes, e):
    K = None
    for q in primes:
        K = cyc(q, e) if K is None else K & cyc(q, e)
    return K if K is not None else units(e)

class Grp:
    """prod ZMod inv, elements as int indices (mixed radix)."""
    def __init__(self, inv):
        self.inv = list(inv)
        self.v = math.prod(inv)
        self.e = 1
        for d in inv:
            self.e = self.e * d // math.gcd(self.e, d)
        self.elts = list(itertools.product(*[range(d) for d in inv]))
        self.idx = {x: i for i, x in enumerate(self.elts)}
    def mul(self, t, i):
        return self.idx[tuple((t * a) % d for a, d in zip(self.elts[i], self.inv))]
    def add(self, i, j):
        return self.idx[tuple((a + b) % d for a, b, d in zip(self.elts[i], self.elts[j], self.inv))]
    def orbits(self, grp):
        seen, out = set(), []
        for i in range(self.v):
            if i in seen:
                continue
            o = sorted({self.mul(t, i) for t in grp})
            seen.update(o); out.append(o)
        return out
