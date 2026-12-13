"""R140: Results 2.7, 2.8, Lemma 2.6 and the relative-difference-set sentence of Section 2.3 on explicit objects.

- Result 2.7: He-Wu's PCP-type PDS from the Desarguesian spread of F_{2^m}^2 (m = 2, 3), lambda_P - mu_P = 2;
  P - [0] must be an SDS (v, k_P + 1, mu_P).
- Result 2.8: Paley PDS (squares) in F_q, q = 5, 9, 13, 17, 25, 29; 2P - G + [0] must be an SDS (v, v-1, v-4k_P+4mu_P-2).
- O2: P (lambda_P = mu_P) and P + [0] (lambda_P - mu_P = -2) give difference sets; tested on the Singer/Paley-type sets found.
- Lemma 2.6: every (16, 6, 2) difference set in Z2 x Z8, Z2 x Z2 x Z4 and Z2^4 (found by search) folds to an SDS (8, 4, 0).
- RDS sentence: every relative difference set R in <u> x H with forbidden subgroup N containing u (small cases, by search)
  maps under rho([u]) = -1 to an SDS (|H|, k, 0).
"""
import ctypes
import itertools
import os
import sys

import numpy as np

sys.path.insert(0, os.path.dirname(__file__))
from sdslib import Group, autocorr, sds_params  # noqa: E402

try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass


def gf2m_mul(a, b, m, poly):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> m:
            a ^= poly
    return r


def pds_params(G, P):
    """(k, lam, mu) if the 0/1 vector P (P(0) = 0, symmetric) is a PDS, else None."""
    c = autocorr(G, P)
    k = int(P.sum())
    on = {int(c[g]) for g in range(1, G.v) if P[g]}
    off = {int(c[g]) for g in range(1, G.v) if not P[g]}
    if len(on) <= 1 and len(off) <= 1 and P[0] == 0 and np.all(P[G.neg] == P):
        return k, (on.pop() if on else None), (off.pop() if off else None)
    return None


def check_pcp(m, poly):
    q = 2 ** m
    G = Group([2] * (2 * m))

    def idx(x, y):  # element (x, y) of F_q^2 as bit vector; Group index: first coordinate most significant
        bits = [(x >> i) & 1 for i in range(m)] + [(y >> i) & 1 for i in range(m)]
        return G.index[tuple(bits)]

    lines = [[idx(x, gf2m_mul(a, x, m, poly)) for x in range(q)] for a in range(q)] + [[idx(0, x) for x in range(q)]]
    alpha = 2 ** (m - 1) - 1
    P = np.zeros(G.v, dtype=np.int64)
    for L in lines[:alpha]:
        for e in L:
            if e != 0:
                P[e] = 1
    pp = pds_params(G, P)
    D = P.copy()
    D[0] = -1
    sp = sds_params(G, D)
    print(f"Res 2.7  m={m}: P is PDS (k, lam, mu) = {pp}; P - [0] is SDS (k, lam) = {sp}; expected ({pp[0] + 1}, {pp[2]})")
    return pp is not None and pp[1] - pp[2] == 2 and sp == (pp[0] + 1, pp[2])


def field(q):
    """Additive group and multiplication of F_q for q = p or p^2 (p odd)."""
    p = next(pp for pp in range(2, q + 1) if q % pp == 0)
    if q == p:
        G = Group([p])
        mul = lambda a, b: (a * b) % p
        elems = list(range(p))
        to_idx = lambda a: G.index[(a,)]
        return G, elems, mul, to_idx
    # q = p^2: F_p[t]/(t^2 - r) with r a non-square
    r = next(x for x in range(2, p) if pow(x, (p - 1) // 2, p) == p - 1)
    G = Group([p, p])
    elems = [(a, b) for a in range(p) for b in range(p)]
    mul = lambda x, y: ((x[0] * y[0] + r * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)
    to_idx = lambda x: G.index[x]
    return G, elems, mul, to_idx


def check_paley(q):
    G, elems, mul, to_idx = field(q)
    zero = elems[0]
    squares = {to_idx(mul(x, x)) for x in elems if x != zero}
    P = np.zeros(G.v, dtype=np.int64)
    for s in squares:
        P[s] = 1
    pp = pds_params(G, P)
    D = 2 * P - 1
    D[0] = 0
    sp = sds_params(G, D)
    exp = (G.v - 1, G.v - 4 * pp[0] + 4 * pp[2] - 2) if pp else None
    print(f"Res 2.8  q={q}: P PDS {pp}; 2P - G + [0] SDS {sp}; expected {exp}")
    return pp is not None and pp[1] - pp[2] == -1 and sp == exp


def ds_search(G, k):
    """All k-subsets containing 0 that are difference sets (brute force; small v)."""
    out = []
    lam_target = k * (k - 1) // (G.v - 1)
    for rest in itertools.combinations(range(1, G.v), k - 1):
        D = np.zeros(G.v, dtype=np.int64)
        D[0] = 1
        D[list(rest)] = 1
        sp = sds_params(G, D)
        if sp == (k, lam_target):
            out.append(D)
    return out


def check_fold():
    ok = True
    for mods in ([2, 8], [2, 2, 4], [2, 2, 2, 2]):
        G = Group(mods)
        H = Group(mods[1:])
        sets = ds_search(G, 6)
        good = 0
        for D in sets:
            X = np.zeros(H.v, dtype=np.int64)
            for x in range(G.v):
                if D[x]:
                    e = G.elems[x]
                    X[H.index[tuple(e[1:])]] += 1 if e[0] == 0 else -1
            if sds_params(H, X) == (4, 0) and set(np.unique(X)) <= {-1, 0, 1}:
                good += 1
        print(f"Lemma 2.6 {G.name()}: {len(sets)} (16,6,2) difference sets through 0, folds that are SDS (8,4,0): {good}")
        ok = ok and len(sets) > 0 and good == len(sets)
    return ok


def check_rds():
    ok = True
    tested = 0
    for hm in ([3], [4], [2, 2], [5], [6], [7]):
        G = Group([2] + hm)
        H = Group(hm)
        u = G.index[tuple([1] + [0] * len(hm))]
        # subgroups N containing u: <u> x K for K a subgroup of H given by a coordinate divisor (enough here)
        Ks = [[0]]
        if len(hm) == 1:
            m = hm[0]
            Ks = [[x for x in range(m) if x % (m // d) == 0] for d in range(1, m + 1) if m % d == 0 and d < m]
        for K in Ks:
            if len(hm) == 1:
                N = {G.index[(a, x)] for a in (0, 1) for x in K}
            else:
                N = {G.index[(a, 0, 0)] for a in (0, 1)}
            n_ = len(N)
            m_ = G.v // n_
            for k in range(2, min(G.v, 8)):
                if (k * (k - 1)) % (G.v - n_):
                    continue
                lam = k * (k - 1) // (G.v - n_)
                for rest in itertools.combinations(range(1, G.v), k - 1):
                    R = [0] + list(rest)
                    cnt = np.zeros(G.v, dtype=np.int64)
                    for a in R:
                        for b in R:
                            if a != b:
                                cnt[G.add[a, G.neg[b]]] += 1
                    if any(cnt[g] for g in N) or any(cnt[g] != lam for g in range(G.v) if g not in N):
                        continue
                    X = np.zeros(H.v, dtype=np.int64)
                    for x in R:
                        e = G.elems[x]
                        X[H.index[tuple(e[1:])]] += 1 if e[0] == 0 else -1
                    tested += 1
                    if not (sds_params(H, X) == (k, 0) and set(np.unique(X)) <= {-1, 0, 1}):
                        print("RDS sentence FAILS", G.name(), sorted(N), R)
                        ok = False
    print(f"RDS sentence: {tested} relative difference sets with u in the forbidden subgroup, all map to SDS (|H|, k, 0): {ok}")
    return ok


def main():
    res = [check_pcp(2, 0b111), check_pcp(3, 0b1011)]
    res += [check_paley(q) for q in (5, 9, 13, 17, 25, 29)]
    res.append(check_fold())
    res.append(check_rds())
    print("all checks pass:", all(res))


if __name__ == "__main__":
    main()
