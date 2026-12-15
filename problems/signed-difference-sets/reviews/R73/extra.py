"""indep.py's F3/F4 over ALL self-conjugate quotients (not only maximal ones; no skip of empty rigid lists) on the
family rows the ideator's rules leave (None or skip in f4p_L.out).  Coverage only, not part of the attack."""
import sys, ast, re, math, time
from indep import *
rows = []
for l in open('../../ideator/l2/f4p_L.out'):
    m = re.match(r"(N\d+) (\d+) (\d+) (-?\d+) (\[.*?\]) L (None|\('skip'.*\))$", l.strip())
    if m: rows.append((m[1], int(m[2]), int(m[3]), int(m[4]), ast.literal_eval(m[5])))
print(len(rows), 'rows', flush=True)
for rid, v, k, lam, fac in rows:
    t0 = time.time(); n, mm, s = row_params(v, k, lam)
    G = Grp(fac); M = mult_M(mm, G.e); orbs = G.orbits(M)
    scd = [d for d in sc_divisors(G, mm) if G.qorder(d) >= 2]
    res = None
    for d in scd:
        if not check_F3(G, M, k, mm, s, d, orbs): res = ('F3', d); break
    if not res:
        for d in scd:
            for d2 in range(1, G.e + 1):
                if G.e % d2 or d2 % d or d2 == d or G.qorder(d2) == G.qorder(d): continue
                p = d2 // d
                if primes_of(p) != [p]: continue
                r = check_F4(G, M, k, lam, mm, s, d, d2, orbs, cap=300000)
                if r is False: res = ('F4', d, d2); break
            if res: break
    print(rid, (v, k, lam), fac, res, round(time.time() - t0, 1), flush=True)
