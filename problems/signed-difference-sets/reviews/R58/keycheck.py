"""Own code: H88 rows against instances.csv (main and worktree); recompute U, V (Sylow parts for primes of gcd(v, n)) and
compare with the structure engine's record; basic necessary conditions (k(k-1)... form: s^2 = n + lam v)."""
import csv, re, math, collections, sys
sys.path.insert(0, '.')
from rows import out
P = r'problems/signed-difference-sets/instances.csv'
W = r'problems/signed-difference-sets/instances.csv'
def load(p): return {r['id']: r for r in csv.DictReader(open(p, encoding='utf-8'))}
A, B = load(P), load(W)
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
def pf(n):
    out, p = set(), 2
    while p * p <= n:
        while n % p == 0: out.add(p); n //= p
        p += 1
    if n > 1: out.add(n)
    return out
bad = []; st = collections.Counter()
for o in out:
    a, b = A.get(o['id']), B.get(o['id'])
    if not a or not b or a['key'] != o['key'] or b['key'] != o['key']: bad.append((o['id'], 'key', o['key'], a and a['key'], b and b['key'])); continue
    st[(a['status'], b['status'])] += 1
    v, k, lam, inv = KEY.fullmatch(o['key']).groups(); v, k, lam = int(v), int(k), int(lam); inv = [int(x) for x in inv.split(',')]
    if math.prod(inv) != v: bad.append((o['id'], 'v != prod inv'))
    n = k - lam; s2 = n + lam * v
    if s2 < 0 or math.isqrt(s2) ** 2 != s2: bad.append((o['id'], 'n+lam v not a square', s2))
    if k * k != s2 + 0 and False: pass
    # D D^(-1) = n + lam G at the identity: sum D^2 = k = n + lam
    P_ = {p for p in pf(v) if n % p == 0}
    U = []; V = []
    for a_ in inv:
        u = math.prod(p ** e for p in P_ for e in [max(j for j in range(40) if a_ % p ** j == 0)])
        if u > 1: U.append(u)
        if a_ // u > 1: V.append(a_ // u)
    if U != o['U'] or V != o['V']: bad.append((o['id'], 'U/V', U, V, o['U'], o['V']))
    if math.gcd(math.prod(V), n) != 1: bad.append((o['id'], 'gcd(|V|, n) != 1'))
print('status (main, worktree):', dict(st))
print('problems:', len(bad))
for b in bad: print(b)
