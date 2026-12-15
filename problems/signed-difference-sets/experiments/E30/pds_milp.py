"""Decide whether a regular (64,21,8,6) PDS exists in an abelian group Z_n1 x ... x Z_nr.
Eigenvalues 5, -3 are rational, so P is fixed by every x -> x^t, gcd(t, exp) = 1 (Galois), i.e. P is a union of
generator classes. MILP: x_C in {0,1} per class, y_K in {0,1} per nontrivial dual class: chi_K(P) = -3 + 8 y_K."""
import itertools, math, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds

import os
V, K_P, EIG_LO, EIG_GAP = 64, int(os.environ.get('PDS_K', 21)), int(os.environ.get('PDS_S', -3)), int(os.environ.get('PDS_GAP', 8))

def classes(ns):
    e = math.lcm(*ns)
    units = [t for t in range(1, e) if math.gcd(t, e) == 1]
    seen, out = set(), []
    for g in itertools.product(*[range(n) for n in ns]):
        if g in seen: continue
        c = sorted({tuple((t * gi) % n for gi, n in zip(g, ns)) for t in units})
        seen.update(c); out.append(c)
    return out

def chi(a, g, ns):
    return np.exp(2j * np.pi * sum(ai * gi / n for ai, gi, n in zip(a, g, ns)))

def solve(ns, extra_cuts=(), time_limit=600):
    cl = classes(ns)
    zero = tuple(0 for _ in ns)
    m = len(cl)
    M = np.zeros((m, m))
    for i, K in enumerate(cl):
        a = K[0]
        for j, C in enumerate(cl):
            s = sum(chi(a, g, ns) for g in C)
            assert abs(s.imag) < 1e-9 and abs(s.real - round(s.real)) < 1e-9
            M[i, j] = round(s.real)
    nt = [i for i, K in enumerate(cl) if K[0] != zero]
    nvar = m + len(nt)
    A, lo, hi = [], [], []
    for r, i in enumerate(nt):
        row = np.zeros(nvar); row[:m] = M[i]; row[m + r] = -EIG_GAP
        A.append(row); lo.append(EIG_LO); hi.append(EIG_LO)
    row = np.zeros(nvar); row[:m] = [len(C) for C in cl]; A.append(row); lo.append(K_P); hi.append(K_P)
    ub = np.ones(nvar)
    for j, C in enumerate(cl):
        if C[0] == zero: ub[j] = 0
    for cut in extra_cuts:  # exclude a found solution x
        row = np.zeros(nvar); row[:m] = [1 if j in cut else -1 for j in range(m)]
        A.append(row); lo.append(-np.inf); hi.append(len(cut) - 1)
    t = time.time()
    res = milp(c=np.zeros(nvar), constraints=LinearConstraint(np.array(A), lo, hi), integrality=np.ones(nvar),
               bounds=Bounds(np.zeros(nvar), ub), options={"time_limit": time_limit})
    dt = time.time() - t
    if res.status == 0:
        P = [g for j, C in enumerate(cl) if res.x[j] > 0.5 for g in C]
        return "FEASIBLE", P, m, dt, res
    return {2: "INFEASIBLE", 1: "TIMEOUT"}.get(res.status, f"status{res.status}"), None, m, dt, res

def is_pds(P, ns):
    S = set(P); zero = tuple(0 for _ in ns)
    if zero in S or len(S) != K_P: return False
    cnt = {}
    for a in P:
        for b in P:
            d = tuple((x - y) % n for x, y, n in zip(a, b, ns)); cnt[d] = cnt.get(d, 0) + 1
    for g in itertools.product(*[range(n) for n in ns]):
        if g == zero: continue
        if cnt.get(g, 0) != (int(os.environ.get('PDS_L', 8)) if g in S else int(os.environ.get('PDS_M', 6))): return False
    return True

if __name__ == "__main__":
    ns = tuple(int(x) for x in sys.argv[1].split(","))
    st, P, m, dt, res = solve(ns)
    print(ns, "classes", m, st, f"{dt:.1f}s", "verified PDS" if P and is_pds(P, ns) else "")
    if P: print(" P =", P)
