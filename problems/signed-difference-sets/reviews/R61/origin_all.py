# C43's origin argument at p = 3 on every H90 row whose group has 3-rank r >= 2 and 3 !| s (independent of the tower).
import math, re
from qimg import row
ids = [l.split()[0] for l in open('rows_src.txt')]
for i in ids:
    key, v, k, l, g = row(i)
    r3 = sum(1 for m in g if m % 3 == 0); n = k - l; s = math.isqrt(n + l * v)
    if r3 < 2 or s % 3 == 0: continue
    B = v // 3; a0 = set()
    for y0 in range(-B, B + 1):
        for y1 in range(-B, B + 1):
            y2 = s - y0 - y1
            if abs(y2) <= B and y0*y0 + y1*y1 + y2*y2 - y0*y1 - y1*y2 - y0*y2 == n and (y1 + 2*y2) % 3 == 0: a0.add(y0)
    out = []
    for r in range(2, r3 + 1):
        if len(a0) != 1: out.append('r=%d values at 0 %s (no forced W(0))' % (r, sorted(a0))); continue
        N = (3**r - 1) // 2; m = (3**(r-1) - 1) // 2; c = v // 3**r; num = N * min(a0) - m * s
        kill = num % 3**(r-1) != 0 or abs(num // 3**(r-1)) > c
        out.append('r=%d %s' % (r, 'KILL' if kill else 'ok'))
    print(i, key, ' '.join(out))
