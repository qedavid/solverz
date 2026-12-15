"""H92 refuter: independent helpers (no code shared with O2). Exact integer arithmetic only."""
import csv, math, itertools, re
from functools import reduce

WT = r"problems/signed-difference-sets"
MAIN = r"problems/signed-difference-sets"
ROWS29 = ["N6009","N6012","N7766","N7767","N10825","N12473","N19411","N26476","N27273","N27277","N27278","N33423",
          "N35517","N35519","N35545","N35547","N35548","N35571","N35573","N43578","N43626","N44234","N44764","N48649",
          "N50514","N50616","N59690","N59691","N64824"]

def parse_key(key):
    m = re.fullmatch(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)", key.replace(" ", ""))
    v, k, lam = int(m[1]), int(m[2]), int(m[3])
    fac = [int(x) for x in m[4].split(",")]
    assert math.prod(fac) == v
    return v, k, lam, fac

def table(path=WT + "/instances.csv"):
    out = {}
    with open(path, encoding="utf-8") as f:
        for r in csv.DictReader(f):
            out[r["id"]] = r
    return out

def factor(n):
    n, out, d = abs(n), {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out

def isqrt_exact(x):
    if x < 0: return None
    r = math.isqrt(x)
    return r if r * r == x else None

def lcm_list(xs):
    return reduce(lambda a, b: a * b // math.gcd(a, b), xs, 1)

def cyc(p, e):
    """the subgroup <p> of (Z/e)^*, e >= 1"""
    if e == 1: return {0}
    s, x = set(), 1 % e
    while True:
        x = x * p % e
        if x in s: break
        s.add(x)
    return s

def selfconj(p, e):
    """p prime, gcd(p, e) = 1: -1 in <p mod e>"""
    assert math.gcd(p, e) == 1
    if e <= 2: return True
    return (e - 1) in cyc(p, e)

def ptype(fac):
    """primary type {prime: sorted exponents desc} of prod Z_fac"""
    t = {}
    for a in fac:
        for p, e in factor(a).items():
            t.setdefault(p, []).append(e)
    return {p: tuple(sorted(es, reverse=True)) for p, es in sorted(t.items())}
