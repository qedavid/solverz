# Exact solver on an arbitrary abelian quotient Gamma = Z_{q1} x ... x Z_{qr} of H, by lifting through a chain
# of quotients. Unknowns (Lemma M): orbit vectors of W = a - b and X = a + b under x -> 2x, with
#   WW* = n,  XX* = n + 2*lam*|ker|*Gamma,  sum W = 2^t,  sum X = k,  0 <= a, b <= |ker|  (|ker| = w/|Gamma|).
# W is enumerated on the ellipsoid sum |O| w_O^2 = n, X = Y + c on sum |O| y_O^2 = n(1-1/|Gamma|) + (k-c|Gamma|)^2/|Gamma|,
# both under the linear constraints "contraction to the coarser quotient = a given coarse solution".
# Autocorrelations are checked by FFT (integers of size << 2^40, error asserted) and the final pairs exactly.
import sys, math, itertools, time
import numpy as np
from lnt import *
from survey import params, scq

class Grp:
    def __init__(self, qs):
        self.qs = tuple(qs); self.N = int(np.prod(qs)) if qs else 1
        self.shape = self.qs if qs else (1,)
        idx = np.arange(self.N).reshape(self.shape)
        coords = np.unravel_index(np.arange(self.N), self.shape)
        dbl = tuple((2*c) % q for c, q in zip(coords, self.shape))
        self.dbl = np.ravel_multi_index(dbl, self.shape)
        neg = tuple((-c) % q for c, q in zip(coords, self.shape))
        self.neg = np.ravel_multi_index(neg, self.shape)
        self.coords = coords
        seen = np.zeros(self.N, bool); orbs = []
        for x in range(self.N):
            if not seen[x]:
                o = []; y = x
                while not seen[y]:
                    seen[y] = True; o.append(y); y = int(self.dbl[y])
                orbs.append(np.array(o))
        self.orbs = orbs
        self.orb_of = np.zeros(self.N, int)
        for i, o in enumerate(orbs): self.orb_of[o] = i
        self.sizes = [len(o) for o in orbs]
    def vec_to_fn(self, v):
        return np.asarray(v, dtype=np.int64)[self.orb_of]
    def autocorr(self, f):
        F = np.fft.fftn(f.reshape(self.shape).astype(float))
        ac = np.fft.ifftn(F * np.conj(F)).real
        r = np.rint(ac)
        assert np.max(np.abs(ac - r)) < 1e-3, "FFT rounding"
        return r.astype(np.int64).ravel()
    def autocorr_exact_ok(self, f, n, mu):
        # exact integer check on orbit representatives
        f = f.astype(np.int64)
        coords = np.array(self.coords)
        for o in self.orbs:
            g = int(o[0])
            gc = [int(c[g]) for c in self.coords]
            sh = tuple((c + gg) % q for c, gg, q in zip(self.coords, gc, self.shape))
            j = np.ravel_multi_index(sh, self.shape)
            s = int(np.dot(f, f[j]))
            if s != (n if g == 0 else 0) + mu: return False
        return True
    def coarse_map(self, cqs):
        """quotient map onto Z_{cq1} x ... (cq_i | q_i, cq_i = 1 allowed): returns (Grp, array fine idx -> coarse idx)"""
        keep = [i for i, c in enumerate(cqs) if c > 1]
        cg = Grp([cqs[i] for i in keep])
        if not keep: return cg, np.zeros(self.N, int)
        cc = tuple(self.coords[i] % cqs[i] for i in keep)
        return cg, np.ravel_multi_index(cc, cg.shape)

def enum_constrained(sizes, groups, mults, targets, T2, cap=20_000_000, lo=None, hi=None):
    """integer v (per fine orbit) with, for each coarse group j: sum_{i in groups[j]} mults[i] v_i = targets[j],
    and sum sizes[i] v_i^2 = T2. Returns list of tuples (ordered as orbits)."""
    r = len(sizes)
    order = []
    for j, gidx in enumerate(groups):
        gs = sorted(gidx, key=lambda i: -sizes[i])
        for pos, i in enumerate(gs): order.append((i, j, pos == len(gs) - 1))
    # minimal square cost still forced by later groups: for group j with target T: >= T^2 / sum(mult^2/size)
    def mincost(j):
        den = sum(mults[i]**2 / sizes[i] for i in groups[j])
        return targets[j]**2 / den if den else (0 if targets[j] == 0 else float('inf'))
    later = [0.0]*(len(groups)+1)
    for j in range(len(groups)-1, -1, -1): later[j] = later[j+1] + mincost(j)
    out = []; v = [0]*r
    L = len(order)
    starts = {}
    p = 0
    for j, gidx in enumerate(groups):
        starts[p] = targets[j]; p += len(gidx)
    def rec2(p, lin, t2):
        if len(out) >= cap: return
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

def solve_level(P, G, coarse=None, verbose=True, cap=20_000_000):
    """coarse = None or (cqs, list of coarse (Wvec, Yvec) pairs as functions on the coarse group (arrays)).
    Returns list of (Wfn, Xfn) arrays on G (functions), complete."""
    t, w0, w1, k, lam = P['t'], P['w0'], P['w1'], P['k'], P['lam']
    n = 4**t; R = 2**t; w = w0*w1
    N = G.N; ker = w // N
    c = (2*k + N)//(2*N); T1 = k - c*N
    T2Y = (n*(N-1) + T1*T1)//N; muY = (T1*T1 - n)//N
    sizes = G.sizes
    if coarse is None:
        groups = [list(range(len(sizes)))]; mults = list(sizes)
        jobs = [((R,), (T1,), None)]
        cmap = None
    else:
        cqs, cpairs = coarse
        CG, cmap = G.coarse_map(cqs)
        fib = N // CG.N
        # coarse orbit of each fine orbit, multiplicity = |O| / |coarse orbit|
        corb = [int(CG.orb_of[cmap[o[0]]]) for o in G.orbs]
        groups = [[] for _ in CG.orbs]
        for i, j in enumerate(corb): groups[j].append(i)
        mults = [sizes[i] // CG.sizes[corb[i]] for i in range(len(sizes))]
        cc = (2*k + CG.N)//(2*CG.N)
        jobs = []
        for (Wc, Xc) in cpairs:
            wt = tuple(int(Wc[o[0]]) for o in CG.orbs)
            # coarse X = sum over fibre of (Y + c) -> coarse Y-target = Xc - fib*c
            yt = tuple(int(Xc[o[0]]) - fib*c for o in CG.orbs)
            jobs.append((wt, yt, (Wc, Xc)))
    sols = []
    cacheW = {}; cacheY = {}
    for (wt, yt, _) in jobs:
        if wt not in cacheW:
            cand = enum_constrained(sizes, groups, mults, wt, n, cap, -ker, ker)
            if len(cand) >= cap: return None
            good = []
            for v in cand:
                f = G.vec_to_fn(v)
                ac = G.autocorr(f)
                if ac[0] == n and not np.any(ac[1:]): good.append(f)
            cacheW[wt] = (len(cand), good)
        if yt not in cacheY:
            cand = enum_constrained(sizes, groups, mults, yt, T2Y, cap, -c, 2*ker - c)
            if len(cand) >= cap: return None
            good = []
            for v in cand:
                f = G.vec_to_fn(v)
                ac = G.autocorr(f)
                if ac[0] == n + muY and np.all(ac[1:] == muY): good.append(f + c)
            cacheY[yt] = (len(cand), good)
        for Wf in cacheW[wt][1]:
            for Xf in cacheY[yt][1]:
                if np.any((Xf - Wf) & 1): continue
                a = (Xf + Wf)//2; b = (Xf - Wf)//2
                if a.min() < 0 or b.min() < 0 or a.max() > ker or b.max() > ker: continue
                sols.append((Wf, Xf))
    if verbose:
        nW = sum(x[0] for x in cacheW.values()); gW = sum(len(x[1]) for x in cacheW.values())
        nY = sum(x[0] for x in cacheY.values()); gY = sum(len(x[1]) for x in cacheY.values())
        print(f"      level {G.qs}: orbits={len(sizes)} jobs={len(jobs)} W cand/ok={nW}/{gW} Y cand/ok={nY}/{gY} pairs={len(sols)}", flush=True)
    # dedupe
    uniq = {}
    for Wf, Xf in sols: uniq[(Wf.tobytes(), Xf.tobytes())] = (Wf, Xf)
    return list(uniq.values())

def solve_chain(P, chain, verbose=True):
    """chain: list of quotient specs, each a tuple of moduli aligned with the final group's invariants (1 = dropped).
    Last entry = the target group. Returns the complete list of solutions on the target, or None if capped."""
    final = chain[-1]
    sols = None; prev = None
    for spec in chain:
        qs = [q for q in spec if q > 1]
        G = Grp(qs)
        if prev is None:
            sols = solve_level(P, G, None, verbose)
        else:
            # coarse spec relative to this level's kept coordinates
            keep = [i for i, q in enumerate(spec) if q > 1]
            cqs = [prev[i] for i in keep]
            sols = solve_level(P, G, (cqs, sols), verbose)
        if sols is None: return None
        if not sols: return []
        prev = spec
    # exact verification of survivors on the final group
    t = P['t']; n = 4**t; N = G.N; w = P['w0']*P['w1']; k = P['k']
    out = []
    for Wf, Xf in sols:
        assert G.autocorr_exact_ok(Wf, n, 0)
        assert G.autocorr_exact_ok(Xf, n, (k*k - n)//N)
        out.append((Wf, Xf))
    return out

if __name__ == "__main__":
    # usage: full.py t mp mm  q1,q2,...  spec1 spec2 ...   (each spec: comma list of moduli, same length)
    t, mp, mm = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    P = [p for p in params(t) if p['mp'] == mp and p['mm'] == mm][0]
    chain = [tuple(int(x) for x in s.split(",")) for s in sys.argv[4:]]
    print(f"(v,k,lam)=({P['v']},{P['k']},{P['lam']}) w0={P['w0']} w1={P['w1']} chain={chain}", flush=True)
    t0 = time.time()
    res = solve_chain(P, chain)
    print("   result:", "CAPPED" if res is None else f"{len(res)} solutions", f"({time.time()-t0:.1f}s)", flush=True)
