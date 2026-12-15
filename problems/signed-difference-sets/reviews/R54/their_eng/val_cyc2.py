# val_cyc.py: A3 against the complete lists of validation/all_*.txt (every SDS with gcd(v, n) > 1 on 12 groups, v <= 22):
# for every (k, lam) with n > 0, gcd(v, n) > 1 and k + lam (v - 1) a square, the number of SDS must agree (0 if absent).
import glob, os, math, collections, sys, time
import join as J, spec4 as spec
from cyc2 import make_row_all
import numpy as np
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
            row = make_row_all(inv, k, lam)
            st = {}
            try:
                norm, mult = None, 1
                if len(inv) == 1 and '--norm' in sys.argv:
                    pp = {J.part(v, [p]) for p in J.prime_factors(v)}
                    norm = lambda c: c['w'] in pp
                    mult = v
                out = spec.spectral_setup(row, 1, [np.array([h]) for h in range(row.nV)], 1, n, k, [s], time.time() + 60, st, 10**7, norm)
            except J.Cut as e:
                tot['cut'] += 1; print(inv, k, lam, 'CUT', e, flush=True); continue
            cnt = sum(1 for X in out if spec.exact_ok(row, 1, X, n, lam)) * mult
            if s == 0: cnt //= 2
            ok = cnt == have.get((k, lam), 0)
            tot['equal' if ok else 'DIFF'] += 1; tot['sets'] += cnt
            if not ok or cnt: print(inv, k, lam, 'A3', cnt, 'list', have.get((k, lam), 0), 'OK' if ok else 'DIFF', flush=True)
print(dict(tot))
