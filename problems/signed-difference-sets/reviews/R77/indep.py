"""Independent recomputation of P, W (T1) and T6 on all open rows of the shape (refuter, G3 review).
Z enumeration: (a) direct DFS for small p; (b) Z fixed by T'' = (cap <q> mod p, q | n' non-self-conjugate) cap squares,
enumerated on T''-orbits.  Kill tests are per-slice option sets + a subset-sum on sum k_j = k."""
import sys, math, itertools, collections, json, time
from rows import *

def order(a, m):
    x, o = a % m, 1
    while x != 1:
        x = x * a % m; o += 1
    return o

def cyc(g, m):
    H, x = {1}, g % m
    while x != 1:
        H.add(x); x = x * g % m
    return H

def selfconj(q, p):
    o = order(q, p)
    return o % 2 == 0 and pow(q, o // 2, p) == p - 1

def autoc_ok(Z, p, target):
    return all(sum(Z[a] * Z[(a + i) % p] for a in range(p)) == target for i in range(1, (p - 1) // 2 + 1))

def z_direct(p, V, n, lam, s, cap=30_000_000):
    N = n + lam * V; out = set(); nodes = [0]
    def dfs(j, Z, ssum, ssq):
        nodes[0] += 1
        if nodes[0] > cap: raise RuntimeError('cap')
        rem = p - j
        if rem == 0:
            if ssum == s and ssq == N and autoc_ok(Z, p, lam * V): out.add(tuple(Z))
            return
        for z in range(-V, V + 1):
            q = ssq + z * z
            if q > N: continue
            r = s - ssum - z; m = rem - 1
            if m == 0:
                if r != 0 or q != N: continue
            elif r * r > m * (N - q): continue
            dfs(j + 1, Z + [z], ssum + z, q)
    dfs(0, [], 0, 0)
    return out

def tpp(p, nV):
    T = set(range(1, p))
    for q, e in fac(nV).items():
        if selfconj(q, p): continue
        T &= cyc(q, p)
    return {t for t in T if pow(t, (p - 1) // 2, p) == 1}

def z_orbit(p, V, n, lam, s, cap=30_000_000):
    T = tpp(p, n // p)
    seen, orbs = set(), []
    for x in range(p):
        if x in seen: continue
        o = sorted({x * t % p for t in T}); seen |= set(o); orbs.append(o)
    N = n + lam * V; out = set(); nodes = [0]
    sizes = [len(o) for o in orbs]
    suf = [0] * (len(orbs) + 1)
    for i in range(len(orbs) - 1, -1, -1): suf[i] = suf[i + 1] + sizes[i]
    def dfs(i, vals, ssum, ssq):
        nodes[0] += 1
        if nodes[0] > cap: raise RuntimeError('cap')
        if i == len(orbs):
            if ssum != s or ssq != N: return
            Z = [0] * p
            for o, z in zip(orbs, vals):
                for x in o: Z[x] = z
            if autoc_ok(Z, p, lam * V):
                for sh in range(p): out.add(tuple(Z[(j + sh) % p] for j in range(p)))
            return
        m = sizes[i]; rest = suf[i + 1]
        for z in range(-V, V + 1):
            q = ssq + m * z * z
            if q > N: continue
            r = s - ssum - m * z
            if rest == 0:
                if r or q != N: continue
            elif r * r > rest * (N - q): continue
            dfs(i + 1, vals + [z], ssum + m * z, q)
    dfs(0, [], 0, 0)
    return out, len(orbs)

def m1_orbit_sizes(p, vf, nV):
    eV = vf[-1] if vf else 1; eG = p * eV
    M = set()
    P = cyc(p, eV) if eV > 1 else {1}
    for t in range(1, eG):
        if math.gcd(t, eG) != 1 or t % p != 1 or (t % eV if eV > 1 else 1) not in P: continue
        if all(t in cyc(q, eG) for q in fac(nV)): M.add(t % eV if eV > 1 else 1)
    pts = list(itertools.product(*[range(f) for f in vf]))
    seen, sizes = set(), []
    for x in pts:
        if x in seen: continue
        o = {tuple(t * c % f for c, f in zip(x, vf)) for t in M}
        seen |= o; sizes.append(len(o))
    return sorted(M), sizes

def pm_reach(sizes):
    R = {(0, 0)}
    for sz in sizes:
        R = R | {(a + sz, b) for a, b in R} | {(a, b + sz) for a, b in R}
    return R

def slice_opts(z, p, V, R6=None):
    out = []
    for kj in range(abs(z), V + 1):
        if (kj - z) % 2 or (V * kj - z * z) % p: continue
        if R6 is not None and ((kj + z) // 2, (kj - z) // 2) not in R6: continue
        out.append(kj)
    return out

def subset_ok(opts, k):
    S = {0}
    for o in opts:
        S = {a + b for a in S for b in o if a + b <= k}
    return k in S

def analyse(rid, v, k, lam, inv, p, zmode):
    n = k - lam; V = v // p; nV = n // p
    s = math.isqrt(n + lam * v); assert s * s == n + lam * v
    vf = vpart(inv, p)
    res = dict(id=rid, p=p, V=V, nV=nV, P=(p >= V + 2 and V >= 3))
    t0 = time.time()
    try:
        if zmode == 'direct': Zs = z_direct(p, V, n, lam, s); norb = p
        else: Zs, norb = z_orbit(p, V, n, lam, s)
    except RuntimeError:
        res['Z'] = 'cap'; return res
    res['nZ'] = len(Zs); res['norb'] = norb
    w_alive = [Z for Z in Zs if subset_ok([slice_opts(z, p, V) for z in Z], k)]
    res['W'] = 'dead' if not w_alive else 'alive'
    if math.gcd(nV, v) == 1:
        M, sizes = m1_orbit_sizes(p, vf, nV)
        R6 = pm_reach(sizes)
        t_alive = [Z for Z in Zs if subset_ok([slice_opts(z, p, V, R6) for z in Z], k)]
        res['T6'] = 'dead' if not t_alive else 'alive'; res['M1'] = len(M); res['orbV'] = len(sizes)
    else:
        res['T6'] = '-'
    res['sec'] = round(time.time() - t0, 1)
    return res

if __name__ == '__main__':
    zmode = sys.argv[1]; pmax = int(sys.argv[2]) if len(sys.argv) > 2 else 10**9
    out = open(f'indep_{zmode}.jsonl', 'w')
    for rid, st, v, k, lam, inv in rows():
        if st != 'open': continue
        for p in shape_primes(v, k, lam, inv):
            if p > pmax: continue
            r = analyse(rid, v, k, lam, inv, p, zmode)
            out.write(json.dumps(r) + '\n'); out.flush()
            print(r, flush=True)
