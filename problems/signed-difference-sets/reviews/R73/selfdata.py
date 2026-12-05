"""For each control set: its M-fixed translate's own data, read off the set, match the orbit bookkeeping of F3/F4
(fibre sum = sum over global orbits of |O|/|pi(O)| d_O; Y' on H' likewise; per-H-orbit (sum, weight) and
(sum, squares, weight) triples lie in the rule's own DP tables)."""
import math
from indep import *
from controls import read_obj, fixed_translate, WT
from construct import singer, twin

def tables_F3(G, M, orbs, d):
    pi = G.quo(d); horbs = list({frozenset(pi(x) for x in o) for o in orbs}); hidx = orbit_of(horbs)
    per = [[] for _ in horbs]
    for o in orbs:
        i = hidx[pi(next(iter(o)))]; per[i].append((o, len(o) // len(horbs[i])))
    return pi, horbs, per

def check_set(name, fac, D, v, k, lam):
    G = Grp(fac); n, m, s = row_params(v, k, lam)
    if n < 4 or m * m != n or math.gcd(v, n) != 1: return None
    if sum(D.values()) < 0: D = {x: -y for x, y in D.items()}
    M = mult_M(m, G.e); orbs = G.orbits(M); Dp, inv = fixed_translate(G, D, s, M)
    assert inv, name
    dval = {o: Dp.get(next(iter(o)), 0) for o in orbs}
    bad = []; nchk = 0
    for d in [d for d in sc_divisors(G, m) if G.qorder(d) >= 2]:
        pi, horbs, per = tables_F3(G, M, orbs, d)
        Y = {}
        for x, y in Dp.items(): Y[pi(x)] = Y.get(pi(x), 0) + y
        totw = 0
        for i, lst in enumerate(per):
            fs = sum(a * dval[o] for o, a in lst); w = sum(len(o) * abs(dval[o]) for o, a in lst)
            totw += w
            for h in horbs[i]:
                if Y.get(h, 0) != fs: bad.append('F3 fibre sum d=%d' % d)
            nchk += 1
        if totw != k: bad.append('F3 weight d=%d' % d)
        for d2 in range(1, G.e + 1):
            if G.e % d2 or d2 % d or d2 == d or G.qorder(d2) == G.qorder(d): continue
            pi2 = G.quo(d2); Y2 = {}
            for x, y in Dp.items(): Y2[pi2(x)] = Y2.get(pi2(x), 0) + y
            h2orbs = list({frozenset(pi2(x) for x in o) for o in orbs}); h2idx = orbit_of(h2orbs)
            yv = {}
            for o in orbs:
                j = h2idx[pi2(next(iter(o)))]; yv[j] = yv.get(j, 0) + len(o) // len(h2orbs[j]) * dval[o]
            for j, o2 in enumerate(h2orbs):
                for p in o2:
                    if Y2.get(p, 0) != yv.get(j, 0): bad.append('F4 Y\' d2=%d' % d2)
            sq = sum(len(h2orbs[j]) * yv.get(j, 0) ** 2 for j in range(len(h2orbs)))
            if sq != m * m + lam * (v // G.qorder(d2)): bad.append('F4 squares d2=%d' % d2)
            nchk += 1
    print(name, (v, k, lam), fac, 'checks=%d' % nchk, 'OK' if not bad else sorted(set(bad)), flush=True)

if __name__ == '__main__':
    for o in 'O95 O69 O59 O98 O70 O149 O68 O60 O63 O36 O37 O99 O448 O39 O511 O512 O58 O38 O107 O2'.split():
        fac, v, k, lam, D = read_obj(WT + '/objects/%s.txt' % o); check_set(o, fac, D, v, k, lam)
    for (p, r, kd) in [(2, 1, 4), (2, 2, 3), (3, 1, 4), (2, 1, 6), (2, 2, 4), (3, 2, 3), (5, 1, 4), (7, 1, 4), (3, 1, 6), (2, 4, 3)]:
        v, Dl = singer(p, r, kd)
        if v > 500: continue
        D = {(x,): 1 for x in Dl}; G = Grp([v]); g = (1,)
        lam = sum(D.get(G.add(x, g), 0) for x in D); check_set('singer%d^%d,%d' % (p, r, kd), [v], D, v, len(D), lam)
        pm = {x: (-1 if x in D else 1) for x in G.el}; lp = sum(s * pm[G.add(x, g)] for x, s in pm.items())
        check_set('singer%d^%d,%d-G-2D' % (p, r, kd), [v], pm, v, v, lp)
    for q in (3, 5, 7, 9, 11, 17):
        fac, Dl = twin(q); G = Grp(fac); D = {tuple(x): 1 for x in Dl}; g = next(x for x in G.el if any(x))
        lam = sum(D.get(G.add(x, g), 0) for x in D); check_set('twin%d' % q, fac, D, len(G.el), len(D), lam)
        pm = {x: (-1 if x in D else 1) for x in G.el}; lp = sum(s * pm[G.add(x, g)] for x, s in pm.items())
        check_set('twin%d-G-2D' % q, fac, pm, len(G.el), len(G.el), lp)
