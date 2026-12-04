"""indep.py's F3 and F4 (ALL self-conjugate quotients, all prime steps) on every exists row with n = m^2 >= 4, gcd 1."""
import csv, re, math
from indep import *
WT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
for x in csv.DictReader(open(WT + '/instances.csv', encoding='utf-8')):
    if x['status'] != 'exists': continue
    v, k, lam, fac = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', x['key']).groups()
    v, k, lam = int(v), int(k), int(lam); fac = [int(t) for t in fac.split(',')]
    n, m, s = row_params(v, k, lam)
    if n < 4 or m * m != n or math.gcd(v, n) != 1: continue
    G = Grp(fac); M = mult_M(m, G.e); orbs = G.orbits(M)
    scd = [d for d in sc_divisors(G, m) if G.qorder(d) >= 2]
    k3 = [d for d in scd if not check_F3(G, M, k, m, s, d, orbs)]
    k4 = []; n4 = 0
    for d in scd:
        for d2 in range(1, G.e + 1):
            if G.e % d2 or d2 % d or d2 == d or G.qorder(d2) == G.qorder(d): continue
            p = d2 // d
            if primes_of(p) != [p]: continue
            n4 += 1; r = check_F4(G, M, k, lam, m, s, d, d2, orbs)
            if r is not True: k4.append((d, d2, r))
    print(x['id'], x['key'], '|M|=%d sc=%s F4pairs=%d' % (len(M), scd, n4), 'PASS' if not k3 and not k4 else ('KILL', k3, k4), flush=True)
