import sys; sys.path.insert(0, '.')
from common import *
from c62_rows import c62_rows
from collections import Counter
def orbits(v, t):
    seen = [0] * v; out = []
    for x in range(v):
        if not seen[x]:
            o = []; y = x
            while not seen[y]: seen[y] = 1; o.append(y); y = y * t % v
            out.append(o)
    return out
def count(ws, k, s):
    C = Counter({(0, 0): 1})
    for w in ws:
        D = Counter()
        for (a, b), c in C.items():
            for y in (-1, 0, 1):
                a2 = a + w * abs(y)
                if a2 <= k: D[(a2, b + w * y)] += c
        C = D
    return C[(k, s)]
if __name__ == '__main__':
    for d in c62_rows():
        v, k, l, t = d['v'], d['k'], d['l'], d['t']; n = k - l
        mult = all(any(pow(p, f, v) == t % v for f in range(v)) for p in factor(n))
        s = math.isqrt(k + l * (v - 1))
        O = orbits(v, t)
        print(d['id'], v, k, l, 't', t, 'mult', mult, 'gcd', math.gcd(v, n), '#orb', len(O), 'cands %.2e' % count([len(o) for o in O], k, s), flush=True)
