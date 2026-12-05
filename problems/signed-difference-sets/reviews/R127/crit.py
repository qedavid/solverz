"""Refuter's independent implementation of the C88 criteria (Theorem A / B kills). Pure Python."""
import math, itertools, re, csv, sys
from math import gcd, isqrt

def primes_of(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def is_prime(n): return n > 1 and primes_of(n) == [n]
def sq(n): return n >= 0 and isqrt(n) ** 2 == n
def two_sq(n):
    # n = a^2 + b^2 ?
    return any(sq(n - a * a) for a in range(isqrt(n) + 1)) if n >= 0 else False

def pfactor_inv(inv, p):
    """Split each Z_d into p-part and p'-part; return (list of p-parts, list of p'-parts)."""
    pp, hp = [], []
    for d in inv:
        q = 1
        while d % p == 0: d //= p; q *= p
        if q > 1: pp.append(q)
        if d > 1: hp.append(d)
    return pp, hp

def lcm_list(xs):
    w = 1
    for x in xs: w = w * x // gcd(w, x)
    return w

def mult_order(a, m):
    if m == 1: return 1
    k, x = 1, a % m
    while x != 1 % m:
        x = x * a % m; k += 1
    return k

def subgroup(q, m):
    s, x = set(), 1 % m
    while x not in s:
        s.add(x); x = x * q % m
    return s

def find_t(ps, w, n, p, s):
    E = ps * w
    T = None
    for q in primes_of(n):
        if q == p: continue
        S = subgroup(q, E)
        T = S if T is None else T & S
    cand = T if T is not None else [x for x in range(E) if gcd(x, E) == 1]
    good = []
    for t in sorted(cand):
        if t % w != 1 % w: continue
        if s == 1:
            if mult_order(t % p, p) == p - 1: good.append(t)
        else:
            if t % (ps // p) == 1 % (ps // p) and t % ps != 1: good.append(t)
    return good

def twist_ok(hp, n, p):
    """(K1) and (K2) by the sufficient tests: real character or order-4 character."""
    if n % p: return True
    m = n // p
    if sq(m): return False
    g = gcd(p - 1, lcm_list(hp) if hp else 1)
    for dl in itertools.product(*[range(d) for d in hp]):
        if not any(dl): continue
        if any((a * g) % d for a, d in zip(dl, hp)): continue
        in2 = all(a % gcd(2, d) == 0 for a, d in zip(dl, hp))
        in4 = all(a % gcd(4, d) == 0 for a, d in zip(dl, hp))
        if not in2: continue            # a real character sees delta; K1 suffices
        if not in4 and not two_sq(m): continue
        return False
    return True

def analyse(inv, v, k, lam, p):
    """Return None if out of scope, else dict with the theorem and the kill reasons."""
    n = k - lam
    if n <= 0 or v % p: return None
    pp, hp = pfactor_inv(inv, p)
    if len(pp) != 1: return None
    ps = pp[0]; s = round(math.log(ps, p))
    h = v // ps
    if gcd(n, h) != 1: return None
    w = lcm_list(hp) if hp else 1
    ts = find_t(ps, w, n, p, s)
    if not ts: return None
    out = dict(p=p, s=s, n=n, h=h, w=w, t=ts[0], noncyc=len(hp) > 0 and lcm_list(hp) != h)
    kills = []
    if s == 1:
        if not twist_ok(hp, n, p): return None
        out['thm'] = 'A'
        if not sq(n): kills.append('nonsquare')
        if n > 4 * h: kills.append('n>4h')
        if p >= 5 and (p - 4) * (n - h) > 3 * lam: kills.append('count')
        if p >= 10 and lam < 2 * n - 2 * h: kills.append('2n-2h')
    else:
        out['thm'] = 'B'
        if (p - 1) * n > (v // (p * p)) * (p * p - 1): kills.append('confine')
    out['kills'] = kills
    return out

def parse_key(key):
    mm = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]*)\]\)", key)
    return int(mm[1]), int(mm[2]), int(mm[3]), [int(x) for x in mm[4].split(",")]

if __name__ == "__main__":
    rows = list(csv.DictReader(open(sys.argv[1], encoding="utf-8")))
    with open(sys.argv[2], "w") as fo:
        for r in rows:
            v, k, lam, inv = parse_key(r['key'])
            for p in primes_of(v):
                if p == 2: continue
                a = analyse(inv, v, k, lam, p)
                if a is None: continue
                fo.write("\t".join(map(str, [r['id'], r['key'], r['status'], p, a['thm'], a['s'], a['n'], a['h'], a['t'], int(a['noncyc']), ",".join(a['kills'])])) + "\n")
