"""H98: the one-zero rule (z = 1) as pure arithmetic over every k = v-1 row of the table; exists rows must survive.
Branches (zero at 0, s >= 0 wlog, mu = lam + v - 2s, 4m = n - 1 + mu):
 n even -> none; n = 3 mod 4 -> N skew -> s = 0 -> lam = -1 (else none);
 n = 1 mod 4 -> N = -N, D symmetric -> trace: s = (c - a) sqrt(n), a + c = v - 1 -> s = 0 or (n square, sqrt n | s, v-1+s/sqrt n even)."""
import csv, re, math, sys
from collections import Counter
path = sys.argv[1]
rows = list(csv.DictReader(open(path, encoding='utf-8')))
out = []
for R in rows:
    mt = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', R['key'])
    v, k, lam = int(mt[1]), int(mt[2]), int(mt[3]); shape = [int(a) for a in mt[4].split(',')]
    if k != v - 1: continue
    assert math.prod(shape) == v
    n = k - lam; s2 = n + lam * v
    if s2 < 0 or math.isqrt(s2) ** 2 != s2: verdict = 'none(s^2)'
    else:
        s = math.isqrt(s2)
        if (k - s) % 2: verdict = 'none(parity)'
        elif n % 2 == 0: verdict = 'none(n even)'
        elif n % 4 == 3: verdict = 'pass(skew,lam=-1)' if lam == -1 else 'none(n=3 mod 4, lam!=-1)'
        else:
            if s == 0: verdict = 'pass(s=0)'
            else:
                r = math.isqrt(n)
                if r * r != n: verdict = 'none(n not square)'
                elif s % r: verdict = 'none(sqrt n !| s)'
                elif (v - 1 + s // r) % 2: verdict = 'none(trace parity)'
                else: verdict = 'pass(trace ok)'
    out.append((R['id'], R['key'], R['status'], verdict))
c = Counter((st, vd.split('(')[0]) for _, _, st, vd in out)
print(c)
for t in out:
    if t[2] == 'exists' and not t[3].startswith('pass'): print('CONFLICT', t)
for t in out:
    if t[2] == 'open' or t[3].startswith('pass(trace'): print(*t, sep='\t')
