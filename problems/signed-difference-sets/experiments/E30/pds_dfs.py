"""Independent check of pds_milp.py: count all regular (64,21,8,6) PDS in Z_n1 x ... x Z_nr by branch and bound over
generator classes (character sums computed exactly as integer Ramanujan-type sums via counting, no floating point)."""
import itertools, math, sys
import numpy as np

K_P, EIGS = 21, (5, -3)

def classes(ns):
    e = math.lcm(*ns); units = [t for t in range(1, e) if math.gcd(t, e) == 1]
    seen, out = set(), []
    for g in itertools.product(*[range(n) for n in ns]):
        if g in seen: continue
        c = sorted({tuple((t * x) % n for x, n in zip(g, ns)) for t in units}); seen.update(c); out.append(c)
    return out

def mobius(n):
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0: return 0
            r = -r
        p += 1
    return -r if n > 1 else r

def ramanujan(q, d):  # sum of primitive q-th roots of unity raised to d: c_q(d)
    return sum(mobius(q // g) * g for g in range(1, q + 1) if q % g == 0 and d % g == 0)

def class_sum(a, C, ns):
    # chi_a(g) = zeta_e^{phase(g)}; class C = generators of <g>; sum over C = |C|/phi(ord) * c_ord(phase)
    e = math.lcm(*ns); g = C[0]
    ph = sum(ai * gi * (e // n) for ai, gi, n in zip(a, g, ns)) % e
    q = e // math.gcd(ph, e)  # order of chi_a(g)
    o = math.lcm(*[n // math.gcd(gi, n) for gi, n in zip(g, ns)])  # order of g
    # chi_a restricted to <g> is a character of order q of a cyclic group of order o; sum over generators of <g>:
    return sum(mobius(o // dd) * dd for dd in range(1, o + 1) if (o // q) % dd == 0)

def run(ns):
    cl = classes(ns); zero = tuple(0 for _ in ns)
    cl = [C for C in cl if C[0] != zero]
    nt = [K for K in classes(ns) if K[0] != zero]
    M = np.array([[class_sum(K[0], C, ns) for C in cl] for K in nt], dtype=np.int64)
    sz = np.array([len(C) for C in cl])
    order = np.argsort(-sz, kind="stable"); M = M[:, order]; sz = sz[order]; cl = [cl[i] for i in order]
    m = len(cl)
    pos = np.cumsum(np.clip(M, 0, None)[:, ::-1], axis=1)[:, ::-1]; neg = np.cumsum(np.clip(M, None, 0)[:, ::-1], axis=1)[:, ::-1]
    pos = np.hstack([pos, np.zeros((len(nt), 1), dtype=np.int64)]); neg = np.hstack([neg, np.zeros((len(nt), 1), dtype=np.int64)])
    suf = np.concatenate([np.cumsum(sz[::-1])[::-1], [0]])
    sols, nodes = [], 0
    def ok(s, j):
        lo, hi = s + neg[:, j], s + pos[:, j]
        return bool(np.all(((lo <= 5) & (hi >= 5)) | ((lo <= -3) & (hi >= -3))))
    def dfs(j, s, size, chosen):
        nonlocal nodes; nodes += 1
        if size == K_P:
            if np.all((s == 5) | (s == -3)): sols.append(list(chosen))
            return
        if j == m or size + suf[j] < K_P or not ok(s, j): return
        if size + sz[j] <= K_P:
            chosen.append(j); dfs(j + 1, s + M[:, j], size + sz[j], chosen); chosen.pop()
        dfs(j + 1, s, size, chosen)
    dfs(0, np.zeros(len(nt), dtype=np.int64), 0, [])
    return len(sols), nodes, m

if __name__ == "__main__":
    ns = tuple(int(x) for x in sys.argv[1].split(","))
    n, nodes, m = run(ns); print(ns, "classes", m, "PDS count", n, "nodes", nodes)
