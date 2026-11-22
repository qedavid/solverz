"""H5 with sq >= 2 (Klein group of real characters inside the squares): Y1, Y2, Y3 at Y0's centre (shifts in V[p-1] only),
all = Y0 mod 2, and (Y0 + e1 Y1 + e2 Y2 + e3 Y3)/2 in [-|U|/4, |U|/4] for e1 e2 e3 = +1. V = Z_q."""
import sys, os, math, itertools, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from z4check import orbit_list
from rows import load
ids = sys.argv[1].split(',')
for r in load():
    if r['id'] not in ids: continue
    q, p, m, s, lam, oU = r['oV'], r['p'], r['m'], r['s'], r['lam'], r['oU']
    assert sum(1 for d in r['U'] if d >= 4) >= 2 and len(r['V']) == 1
    c = oU // 4; mu0 = lam * oU // 4
    L1 = orbit_list(q, p, m, m * m, 0, oU // 2); L0 = orbit_list(q, p, s // 2, m * m + mu0, mu0, oU // 2)
    fix = [h for h in range(q) if ((p - 1) * h) % q == 0]
    C = [sg * np.roll(Y, h) for Y in L1 for h in fix for sg in (1, -1)]
    sols = 0
    for Y0 in L0:
        Cs = [Y for Y in C if not np.any((Y - Y0) % 2)]
        for Y1, Y2, Y3 in itertools.product(Cs, repeat=3):
            if all(np.abs(Y0 + e1 * Y1 + e2 * Y2 + e1 * e2 * Y3).max() <= 2 * c for e1 in (1, -1) for e2 in (1, -1)): sols += 1
    print(r['id'], (r['v'], r['k'], r['lam']), 'U', r['U'], 'V', r['V'], 'm', m, '|L1|', len(L1), '|L0|', len(L0), 'V[p-1]', fix, 'solutions', sols)
