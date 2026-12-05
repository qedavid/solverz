# Independent group setup for the fixed-subgroup restriction rule (refuter's own code).
import math, itertools, csv, re

def primes_of(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def lcm_list(xs):
    r = 1
    for x in xs: r = r * x // math.gcd(r, x)
    return r

def mult_order(t, o):
    if o == 1: return 1
    j, y = 1, t % o
    while y != 1:
        y = y * t % o; j += 1
    return j

def powers(p, e):
    s, y = set(), 1 % e
    while y not in s:
        s.add(y); y = y * p % e
    return s

def multiplier_group(n, e):
    """All t mod e, gcd(t,e)=1, lying in <p> mod e for every prime p | n."""
    if e == 1: return [0]
    ps = primes_of(n)
    pw = [powers(p, e) for p in ps]
    return [t for t in range(1, e) if math.gcd(t, e) == 1 and all(t in P for P in pw)]

def elements(grp): return list(itertools.product(*[range(m) for m in grp]))

def act(t, x, grp): return tuple(t * a % m for a, m in zip(x, grp))

def add(x, y, grp): return tuple((a + b) % m for a, b, m in zip(x, y, grp))

def elt_order(x, grp): return lcm_list([m // math.gcd(a, m) for a, m in zip(x, grp)])

def cyclic_sub(t, e):
    return frozenset(powers(t, e))

def restriction_problems(grp, n):
    """For each cyclic subgroup <t> of M (t != 1): F, m (gcd of <t>-orbit sizes off F),
    M-orbit index of each element of F, translation tables for every g in F \ {0}."""
    e = lcm_list(grp)
    M = multiplier_group(n, e)
    G = elements(grp)
    seen, out = set(), []
    for t in M:
        if t % e == 1 % e: continue
        key = cyclic_sub(t, e)
        if key in seen: continue
        seen.add(key)
        F = [x for x in G if act(t, x, grp) == x]
        Fs = set(F)
        m = 0
        for x in G:
            if x not in Fs:
                m = math.gcd(m, mult_order(t, elt_order(x, grp)))
        idx = {x: i for i, x in enumerate(F)}
        parent = list(range(len(F)))
        def find(i):
            while parent[i] != i:
                parent[i] = parent[parent[i]]; i = parent[i]
            return i
        for x in F:
            for u in M:
                y = act(u, x, grp)
                assert y in Fs
                a, b = find(idx[x]), find(idx[y])
                if a != b: parent[a] = b
        roots = {}
        orb = [roots.setdefault(find(i), len(roots)) for i in range(len(F))]
        zero = tuple(0 for _ in grp)
        tables = [[idx[add(x, g, grp)] for x in F] for g in F if g != zero]
        out.append(dict(t=t, tord=len(key), F=F, m=m, orb=orb, R=len(roots), tables=tables, M=M))
    return M, out

def load_rows(path='instances.csv'):
    rows = {}
    for r in csv.DictReader(open(path, encoding='utf-8')):
        mm = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d, ]*)\]\)', r['key'])
        v, k, lam = int(mm.group(1)), int(mm.group(2)), int(mm.group(3))
        grp = [int(x) for x in mm.group(4).split(',')]
        assert math.prod(grp) == v
        s2 = k + lam * (v - 1)
        s = math.isqrt(s2) if s2 >= 0 else -1
        rows[r['id']] = dict(id=r['id'], key=r['key'], v=v, k=k, lam=lam, n=k - lam, grp=grp,
                             s=s, s_ok=(s >= 0 and s * s == s2), status=r['status'])
    return rows
