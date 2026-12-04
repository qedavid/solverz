"""Refuter's own B1 (defects) + B2 (pair budgets) check on given rows, Z from indep.z_direct / z_orbit.
Usage: python b12.py N630 N631 ...   (weak=1 uses the ideator's T >= V - h; default uses T >= h(V - h))."""
import sys, math, itertools
from rows import *
import indep

def divisors(m): return [d for d in range(1, m + 1) if m % d == 0]

def options(z, p, V, nV, strong):
    out = []
    for k in range(abs(z), V + 1):
        if (k - z) % 2 or (V * k - z * z) % p: continue
        T = (V * k - z * z) // p
        for h in divisors(V):
            if k % h or z % h: continue
            if h == V:
                if T == 0 and k in (0, V) and abs(z) == k: out.append((k, h, T, 0))
                continue
            if k == 0 or (k == V and abs(z) == V): continue          # constant slices have period V
            dmax = min(nV, (2 * k - 1) // p)
            if strong and dmax < h: continue                         # d_j(g) is a positive multiple of h
            if T < (h * (V - h) if strong else V - h) or T > (V - h) * dmax: continue
            out.append((k, h, T, dmax))
    return out

def floor_w(dz, dk, p, u):
    w = max(abs(dz), abs(dk))
    while (w - dz) % 2 or (w - u * dz * dz) % p: w += 1
    return w

def row_alive(rid, strong=True, cap=5_000_000):
    for r in rows():
        if r[0] == rid: _, st, v, k, lam, inv = r
    out = {}
    for p in shape_primes(v, k, lam, inv):
        n = k - lam; V = v // p; nV = n // p; u = pow(V, -1, p)
        s = math.isqrt(n + lam * v); vf = vpart(inv, p); cyclic = len(vf) <= 1
        Zs = indep.z_direct(p, V, n, lam, s) if p <= 7 else indep.z_orbit(p, V, n, lam, s)[0]
        reps, seen = [], set()
        for Z in sorted(Zs):
            if Z in seen: continue
            for sh in range(p): seen.add(tuple(Z[(j + sh) % p] for j in range(p)))
            reps.append(Z)
        alive = 0; nodes = [0]
        for Z in reps:
            if max(abs(z) for z in Z) > V: continue
            ops = [options(z, p, V, nV, strong) for z in Z]
            if any(not o for o in ops): continue
            lo = [min(o[0] for o in op) for op in ops]; hi = [max(o[0] for o in op) for op in ops]
            def leaf(ch):
                if cyclic:
                    for e in divisors(V)[1:]:
                        nonper = [c for c in ch if c[1] % e]
                        if not nonper or sum(c[1] for c in nonper) > nV or sum(c[3] for c in nonper) < nV: return False
                for i in range(1, (p - 1) // 2 + 1):
                    if sum(floor_w(Z[(j + i) % p] - Z[j], ch[(j + i) % p][0] - ch[j][0], p, u) for j in range(p)) > 2 * n:
                        return False
                return True
            found = []
            def dfs(j, ch, ks):
                nodes[0] += 1
                if nodes[0] > cap: raise RuntimeError('cap')
                if found: return
                if j == p:
                    if ks == k and leaf(ch): found.append(ch)
                    return
                for o in ops[j]:
                    t = ks + o[0]
                    if t + sum(lo[j + 1:]) > k or t + sum(hi[j + 1:]) < k: continue
                    dfs(j + 1, ch + [o], t)
            dfs(0, [], 0)
            if found: alive += 1
        out[p] = (len(reps), alive, nodes[0])
    return out

if __name__ == '__main__':
    strong = '--weak' not in sys.argv
    for rid in [a for a in sys.argv[1:] if not a.startswith('--')]:
        try: print(rid, row_alive(rid, strong), flush=True)
        except RuntimeError as e: print(rid, 'CAP', flush=True)
