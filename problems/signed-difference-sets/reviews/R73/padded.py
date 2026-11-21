"""Non-cyclic positive controls: a CW(v, m^2) (found by M-invariant search) padded by a point mass on U, i.e.
D = [0_U] x W on U x Z_v; an SDS (|U|v, m^2, 0).  Exercises groups with 2-rank >= 2 like the kills on [2, 2, 22]."""
import itertools
from indep import *
from controls import control
from enum_rows import enum_sds

def find_cw(v, m):
    G = Grp([v]); M = mult_M(m, G.e); orbs = G.orbits(M)
    ok, nodes = enum_sds(G, M, orbs, m * m, 0, m, 10**7)
    return ok

def find_cw_vec(v, m):
    import enum_rows
    G = Grp([v]); M = mult_M(m, G.e); orbs = G.orbits(M)
    # re-run enum to capture the vector
    found = []
    orbs_s = sorted(orbs, key=len, reverse=True)
    def rec(i, vec, w, sm):
        if found: return
        if w == m * m and sm == m:
            for g in range(1, v):
                if sum(vec.get(x, 0) * vec.get((x + g) % v, 0) for x in range(v)) != 0: return
            found.append(dict(vec)); return
        if i == len(orbs_s) or w > m * m: return
        for dv in (0, 1, -1):
            o = orbs_s[i]
            nv = dict(vec)
            if dv:
                for (x,) in o: nv[x] = dv
            rec(i + 1, nv, w + (len(o) if dv else 0), sm + dv * len(o))
    rec(0, {}, 0, 0)
    return found[0] if found else None

log = open('controls_padded.out', 'a')
for v, m, Us in [(13, 3, [[2, 2], [2, 2, 2], [4], [2, 4], [5], [2, 2, 5]]), (7, 2, [[3], [3, 3], [5], [3, 5]]),
                 (31, 5, [[2], [2, 2], [3], [2, 2, 3]]), (21, 4, [[5], [5, 5]])]:
    W = find_cw_vec(v, m)
    if W is None: print('no CW', v, m); continue
    for U in Us:
        fac = U + [v]; D = {}
        for x, sg in W.items():
            if sg: D[tuple([0] * len(U)) + (x,)] = sg
        V = math.prod(fac)
        if V > 500: continue
        control('CW(%d,%d)x%s' % (v, m * m, U), fac, V, m * m, 0, D, log)
