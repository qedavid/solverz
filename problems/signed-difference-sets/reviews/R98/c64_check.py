"""C64 (S8, line blocks): own implementation of TypeOk / excluded from the claim and LineBlocks.lean's definitions,
row hypotheses from the key, table-wide controls, and fibre types measured on stored sets."""
import sys, re, itertools
sys.path.insert(0, '.')
from common import *
def even(x): return 1 if x % 2 == 0 else 0
def kof(q, D, r): return D * D + (q - 1) * r
def free_ok(q, kc, D): return abs(D) <= q and q * abs(D) <= kc and q * even(D) <= q * q - kc
def own_ok(q, kc, D, e):
    a, b = D + e * (1 - q), D + e
    return abs(a) <= q and abs(b) <= q and abs(a) + (q - 1) * abs(b) <= kc and even(a) + (q - 1) * even(b) <= q * q - kc
def type_ok(q, D, a, b):
    r = a + b; kc = kof(q, D, r)
    return (r <= q + 1 and kc <= q * q and (D + a - b) % q == 0 and (r == q + 1 or free_ok(q, kc, D))
            and (a == 0 or own_ok(q, kc, D, 1)) and (b == 0 or own_ok(q, kc, D, -1)))
def rset(q, D): return {a + b for a in range(q + 2) for b in range(q + 2) if type_ok(q, D, a, b)}
def reach(R, m, N):
    S = {0}
    for _ in range(m): S = {s + r for s in S for r in R if s + r <= N}
    return N in S
def excluded(q, c, k):
    for t in range(-(q + 1), q + 2):
        for e in (1, -1):
            if k != q * q + c * t * t + 2 * e * t: continue
            R0, R = rset(q, t + e), rset(q, t)
            if any(reach(R, c - 1, q + 1 - r0) for r0 in R0): return False
    return True
def shape(v, k, l, ms):
    """S8's hypotheses from the key: n = q^2, q odd prime, Sylow q = (Z_q)^2, V = rest, |V| >= 2, q^i = -1 on V."""
    n = k - l; q = math.isqrt(n) if n > 0 else 0
    if q * q != n or q < 3 or not isprime(q): return None
    qpart = [x for x in (m for m in ms) if x % q == 0]
    if len(qpart) != 2 or any(x % (q * q) == 0 for x in ms): return None
    c = v // (q * q)
    if c < 2 or math.gcd(c, q) != 1: return None
    expV = 1
    for x in ms:
        y = x // q if x % q == 0 else x
        expV = expV * y // math.gcd(expV, y)
    o = order(q % expV, expV) if expV > 1 else 1
    if expV > 2 and not any(pow(q, i, expV) == expV - 1 for i in range(1, o + 1)): return None
    return q, c
if __name__ == '__main__':
    R = rows(); mine = ids('C64'); bad = []
    for i in mine:
        v, k, l, ms = parse(R[i]['key']); s = shape(v, k, l, ms)
        if not s or not excluded(s[0], s[1], k): bad.append(i)
    print('C64 rows', len(mine), 'not reproduced', bad)
    hit = {}
    for i, r in R.items():
        v, k, l, ms = parse(r['key']); s = shape(v, k, l, ms)
        if s:
            hit.setdefault((r['status'], excluded(s[0], s[1], k)), []).append(i)
    print({x: len(y) for x, y in hit.items()})
    print('exists & excluded:', hit.get(('exists', True), []))
    print('open & excluded:', hit.get(('open', True), [])[:30])
    ex = set(hit.get(('none', True), [])); print('excluded none rows not in C64 file:', len(ex - set(mine)))
