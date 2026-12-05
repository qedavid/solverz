"""Do the controls have teeth?  Broken variants of the rules must kill some known rows: (a) M = all units mod exp G,
(b) F4 squares target m^2 + lam*(c'-1), (c) h0 allowed only at 0 replaced by: h0 required NOT fixed (skip size-1 orbits)
-- here (c) is emulated by s -> s + 2 (wrong sign sum)."""
import csv, re, math
import indep
from indep import *
WT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
rows = []
for x in csv.DictReader(open(WT + '/instances.csv', encoding='utf-8')):
    if x['status'] != 'exists': continue
    v, k, lam, fac = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', x['key']).groups()
    v, k, lam = int(v), int(k), int(lam); fac = [int(t) for t in fac.split(',')]
    n, m, s = row_params(v, k, lam)
    if n < 4 or m * m != n or math.gcd(v, n) != 1: continue
    rows.append((x['id'], v, k, lam, fac, m, s))
def verdict(v, k, lam, fac, m, s, Mfun, sqshift=0):
    G = Grp(fac); M = Mfun(m, G.e); orbs = G.orbits(M)
    scd = [d for d in sc_divisors(G, m) if G.qorder(d) >= 2]
    for d in scd:
        if not check_F3(G, M, k, m, s, d, orbs): return 'F3'
        for d2 in range(1, G.e + 1):
            if G.e % d2 or d2 % d or d2 == d or G.qorder(d2) == G.qorder(d): continue
            p = d2 // d
            if primes_of(p) != [p]: continue
            if check_F4(G, M, k, lam + 0, m, s, d, d2, orbs) is False and sqshift == 0: return 'F4'
            if sqshift:
                # wrong square target: emulate lam*(c'-1) by passing lam' with lam'*c' = lam*(c'-1)  (only if integral)
                c2 = v // G.qorder(d2)
                if (lam * (c2 - 1)) % c2 == 0 and check_F4(G, M, k, lam * (c2 - 1) // c2, m, s, d, d2, orbs) is False: return 'F4wrong'
    return None
allunits = lambda m, e: [t for t in range(e) if math.gcd(t, e) == 1]
cnt = {'units': 0, 'sqshift': 0, 'sum+2': 0}
for rid, v, k, lam, fac, m, s in rows:
    a = verdict(v, k, lam, fac, m, s, allunits)
    b = verdict(v, k, lam, fac, m, s, mult_M, sqshift=1)
    c = verdict(v, k, lam, fac, m, s + 2, mult_M)
    cnt['units'] += bool(a); cnt['sqshift'] += bool(b); cnt['sum+2'] += bool(c)
    print(rid, (v, k, lam), fac, 'M=all units:', a, '| wrong squares:', b, '| s+2:', c, flush=True)
print(cnt, 'of', len(rows))
