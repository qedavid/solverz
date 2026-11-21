"""Recompute the ideator's F3/F4 kills with indep.py; argv: hits file, optional id filter (comma list), optional max v."""
import sys, ast, time
from indep import *
path = sys.argv[1]
ids = set(sys.argv[2].split(',')) if len(sys.argv) > 2 and sys.argv[2] != '-' else None
vmax = int(sys.argv[3]) if len(sys.argv) > 3 else 10**9
for line in open(path):
    f = line.rstrip('\n').split('\t')
    rid, v, k, lam = f[0], int(f[1]), int(f[2]), int(f[3]); fac = ast.literal_eval(f[4]); res = ast.literal_eval(f[7])
    if res[0] == 'skip': continue
    if ids and rid not in ids: continue
    if v > vmax: continue
    t0 = time.time()
    n, m, s = row_params(v, k, lam)
    G = Grp(fac); M = mult_M(m, G.e); orbs = G.orbits(M)
    scd = [d for d in sc_divisors(G, m) if G.qorder(d) >= 2]
    if res[0] == 'F3':
        d = res[1]
        ok_sc = d in scd
        feas = check_F3(G, M, k, m, s, d, orbs)
        print(rid, (v, k, lam), fac, 'F3 d=%d' % d, 'sc' if ok_sc else 'NOT-SC', 'feasible' if feas else 'KILL-CONFIRMED',
              '|M|=%d' % len(M), round(time.time() - t0, 1), flush=True)
    else:
        d, d2 = res[1], res[2]
        ok_sc = d in scd
        feas = check_F4(G, M, k, lam, m, s, d, d2, orbs)
        print(rid, (v, k, lam), fac, 'F4 d=%d d2=%d' % (d, d2), 'sc' if ok_sc else 'NOT-SC',
              {True: 'feasible', False: 'KILL-CONFIRMED', None: 'capped'}[feas], '|M|=%d' % len(M), round(time.time() - t0, 1), flush=True)
