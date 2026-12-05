# val_nc.py: spec5.spectral_all against the complete lists (validation/all_*.txt): counts per (k, lam), 0 where absent.
import glob, os, math, collections, sys, time
import numpy as np
import join as J, spec4 as S4, spec6 as spec5
from cyc2 import make_row_all
V = os.path.join(os.path.dirname(os.path.abspath(__file__)), *['..'] * 3, 'library', 'coverage', 'validation')
tot = collections.Counter()
for f in sorted(glob.glob(os.path.join(V, 'all_*.txt')), key=lambda s: (len(s), s)):
    inv = [int(x) for x in os.path.basename(f)[4:-4].split('x')]
    v = math.prod(inv)
    have = collections.Counter()
    for line in open(f):
        p = line.split()
        if len(p) != 3 or p[0] == 'group': continue
        have[(int(p[0]), int(p[1]))] += 1
    for k in range(1, v + 1):
        for lam in range(-k, k + 1):
            n = k - lam
            if n <= 0 or math.gcd(v, n) == 1: continue
            s2 = k + lam * (v - 1)
            if s2 < 0 or math.isqrt(s2) ** 2 != s2: continue
            s = math.isqrt(s2)
            row = make_row_all(inv, k, lam); st = {}
            try: out = spec5.spectral_all(row, n, k, s, time.time() + 60, st, first_only=False)
            except J.Cut as e: tot['cut'] += 1; print(inv, k, lam, 'CUT', e, flush=True); continue
            cnt = len(out) * v
            if s == 0: cnt //= 2
            ok = cnt == have.get((k, lam), 0)
            tot['equal' if ok else 'DIFF'] += 1; tot['sets'] += cnt
            if not ok: print(inv, k, lam, 'A3', cnt, 'list', have.get((k, lam), 0), 'DIFF', st, flush=True)
print(dict(tot))
