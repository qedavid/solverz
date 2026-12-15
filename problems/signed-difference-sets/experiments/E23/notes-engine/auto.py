# Automatic driver: for every (parameter set, abelian group H) that passes Lemma Q and OU (survey2.py), build chains
# of cyclic quotients Z_{p1} -> Z_{p1 p2} -> ... (primes of |H|; such a quotient exists for EVERY abelian group of
# that order) and run the exact lifting solver of full.py. A level with no solution kills every group of that order.
# A node/candidate limit makes a level "capped" (no conclusion).
import sys, math, time, itertools
import numpy as np
import full
from full import Grp, solve_level
from lnt import *
from survey import params, scq
from survey2 import group_types, ou_test, gname, ord2

class Capped(Exception): pass

NODE_LIMIT = 30_000_000

def enum_limited(sizes, groups, mults, targets, T2, cap=20_000_000, lo=None, hi=None):
    r = len(sizes)
    order = []
    for j, gidx in enumerate(groups):
        gs = sorted(gidx, key=lambda i: -sizes[i])
        for pos, i in enumerate(gs): order.append((i, j, pos == len(gs) - 1))
    def mincost(j):
        den = sum(mults[i]**2 / sizes[i] for i in groups[j])
        return targets[j]**2 / den
    later = [0.0]*(len(groups)+1)
    for j in range(len(groups)-1, -1, -1): later[j] = later[j+1] + mincost(j)
    out = []; v = [0]*r; L = len(order); nodes = [0]
    starts = {}; p = 0
    for j, gidx in enumerate(groups):
        starts[p] = targets[j]; p += len(gidx)
    def rec2(p, lin, t2):
        nodes[0] += 1
        if nodes[0] > NODE_LIMIT or len(out) >= cap: raise Capped()
        if p == L:
            if t2 == 0: out.append(tuple(v))
            return
        if p in starts: lin = starts[p]
        i, j, last = order[p]
        s = sizes[i]; mu = mults[i]
        budget = t2 - later[j+1] + 1e-9
        if budget < 0: return
        if last:
            if lin % mu: return
            x = lin // mu
            c = s*x*x
            if c <= budget and (lo is None or lo <= x <= hi):
                v[i] = x; rec2(p+1, 0, t2 - c); v[i] = 0
            return
        m = math.isqrt(int(budget) // s)
        x0, x1 = -m, m
        if lo is not None: x0 = max(x0, lo); x1 = min(x1, hi)
        for x in range(x0, x1+1):
            v[i] = x
            rec2(p+1, lin - mu*x, t2 - s*x*x)
        v[i] = 0
    rec2(0, 0, T2)
    return out

full.enum_constrained = enum_limited

def try_chain(P, primes, verbose=True):
    """primes: ordered list of distinct primes of w. Returns ('dead', q) | ('alive', q, nsol) | ('capped', q)."""
    sols = None; prev = None
    for i in range(1, len(primes)+1):
        qs = primes[:i]
        N = math.prod(qs)
        G = Grp(qs)
        cap = max(2000, min(3_000_000, 300_000_000 // N))
        try:
            if prev is None:
                sols = solve_level(P, G, None, verbose, cap)
            else:
                sols = solve_level(P, G, (prev + [1], sols), verbose, cap)
        except Capped:
            return ('capped', N)
        if sols is None: return ('capped', N)
        if not sols: return ('dead', N)
        prev = list(qs)
    return ('alive', math.prod(primes), len(sols))

if __name__ == "__main__":
    T0, T1 = int(sys.argv[1]), int(sys.argv[2])
    tlim = float(sys.argv[3]) if len(sys.argv) > 3 else 600.0
    for t in range(T0, T1+1):
        for P in params(t):
            dead, info, f0, f1 = scq(P)
            if dead: continue
            w = P['w0']*P['w1']
            groups = [g for g in group_types(w) if ou_test(P, g) is None]
            if not groups: continue
            print(f"t={t} (v,k,lam)=({P['v']},{P['k']},{P['lam']}) mp={P['mp']} mm={P['mm']} w={factor(w)}; "
                  f"groups passing Q+OU: {[gname(g) for g in groups]}", flush=True)
            primes = sorted(factor(w), key=lambda p: ((p - 1)//ord2(p), p))   # few orbits first
            orders = [primes]
            if len(primes) > 1:
                orders.append(sorted(primes, key=lambda p: -ord2(p)))
                orders.append(list(reversed(primes)))
            verdict = None; tried = set()
            t0 = time.time()
            for od in orders:
                if tuple(od) in tried: continue
                tried.add(tuple(od))
                print(f"   chain primes {od}", flush=True)
                res = try_chain(P, od)
                print(f"   -> {res}", flush=True)
                if res[0] == 'dead':
                    verdict = f"DEAD for every abelian group of order {w} (quotient Z_{res[1]})"; break
                if res[0] == 'alive':
                    verdict = f"ALIVE on Z_rad = Z_{res[1]}: {res[2]} solutions (prime-power parts not used yet)"; break
                if time.time() - t0 > tlim: break
            print(f"   => {verdict or 'UNDECIDED (capped)'}  [{time.time()-t0:.0f}s]", flush=True)
