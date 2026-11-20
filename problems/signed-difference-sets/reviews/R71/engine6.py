"""Check 2: rerun transfer-a's comp_quot2.feasible / feasible_nopairs on the 6 rows; print the HiGHS status and message."""
import sys, math
sys.dont_write_bytecode = True
sys.path.insert(0, r'F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/ideator/2026-11-15-transfer-a')
import numpy as np, scipy.optimize as so
_orig = so.milp; LOG = []
def spy(*a, **kw):
    r = _orig(*a, **kw); LOG.append((r.status, r.message)); return r
import comp_quot2, comp_quot
comp_quot2.milp = spy; comp_quot.milp = spy
import milp_quot
from rlib import rows, parse
R = {r['id']: r for r in rows()}
for i in ['N10153', 'N25247', 'N25248', 'N33149', 'N33150', 'N39732']:
    v, k, lam, g = parse(R[i]['key']); n = k - lam; m = math.isqrt(n); s = math.isqrt(k + lam * (v - 1))
    for e in milp_quot.rigid_divisors(g, n):
        h = 1
        for a in g: h *= math.gcd(a, e)
        c = v // h
        LOG.clear(); f = comp_quot2.feasible(v, k, lam, c, s, m); l1 = list(LOG)
        LOG.clear(); f2 = comp_quot2.feasible_nopairs(v, k, lam, c, s, m); l2 = list(LOG)
        print(i, 'e', e, 'h', h, 'c', c, 'feasible', f, l1, 'nopairs', f2, l2)
