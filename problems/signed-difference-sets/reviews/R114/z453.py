# (2718,286,30) on Gamma = Z_3 x Z_p, p = 151, by a route that shares nothing with scratch/lander/full.py:
# no chain, no ellipsoid on Gamma. Structure used (ord_p(2) odd, so <4> = <2> mod p):
#   a 2-invariant f on Z_3 x Z_p is f = [0](x)U + ([1]+[2])(x)V with U, V 2-invariant on Z_p;
#   characters: (trivial, chi) -> chi(U+2V), (non-trivial, chi) -> chi(U-V).
#   So  f f* = n + mu*Gamma  <=>  P := U+2V has PP* = n + 3mu*Z_p  and  Q := U-V has QQ* = n  (in Z[Z_p]),
#   and (U, V) = ((P+2Q)/3, (P-Q)/3): pairs (P, Q) with P = Q (mod 3) entrywise.
# The reduction itself is tested against direct enumeration on small groups (selftest).
import sys, itertools, math
import numpy as np
from rlib import *

def split_solutions(p, n, total, lo, hi, PP, QQ):
    # all f = (U, V) on Z_3 x Z_p from P in PP, Q in QQ (orbit vectors on Z_p), lo <= f <= hi
    out = []
    for P in PP:
        for Q in QQ:
            if any((x - y) % 3 for x, y in zip(P, Q)): continue
            U = tuple((x + 2 * y) // 3 for x, y in zip(P, Q))
            V = tuple((x - y) // 3 for x, y in zip(P, Q))
            if min(U) < lo or min(V) < lo or max(U) > hi or max(V) > hi: continue
            out.append((U, V))
    return out

def to_gamma(G3p, Gp, U, V):
    # orbit vector on Gamma([3, p]) of f = [0](x)U + ([1]+[2])(x)V
    vec = []
    for r in G3p.reps:
        i, y = (int(c) for c in G3p.coords[r])
        vec.append((U if i == 0 else V)[Gp.orb[y]])
    return vec

def selftest():
    # the reduction against direct enumeration: all 2-invariant f on Z_3 x Z_p with f f* = n, sum s, |f| <= B
    for (p, n, B) in [(7, 16, 2), (7, 16, 4), (7, 64, 3), (23, 16, 2), (31, 16, 1), (31, 64, 2), (7, 4, 2), (23, 64, 2)]:
        assert mult_order(2, p) % 2 == 1
        s = math.isqrt(n)
        Gp = Gamma([p]); G = Gamma([3, p])
        direct, _ = all_invariant(G, n, 0, s, -B, B)
        tot = []
        for sq in (s, -s):
            PP, _ = all_invariant(Gp, n, 0, s, -3 * B, 3 * B)
            QQ, _ = all_invariant(Gp, n, 0, sq, -2 * B, 2 * B)
            tot += [tuple(to_gamma(G, Gp, U, V)) for (U, V) in split_solutions(p, n, s, -B, B, PP, QQ)]
        ok = sorted(tot) == sorted(direct)
        print(f"selftest Z_3 x Z_{p}, n={n}, |f|<={B}: direct {len(direct)}, via (P,Q) {len(tot)} -> {'OK' if ok else 'FAIL'}")
        assert ok
    # with mu != 0: X-type equations of small family members on Z_3 x Z_p do not exist with ord_p(2) odd and tiny size;
    # test the X-type reduction on (2718,286,30) itself against brute-force autocorrelation below instead.

if __name__ == "__main__":
    selftest()
    p = 151
    P = [x for x in family(4) if x["m"] == 15][0]
    n, R, k, lam, w = P["n"], P["R"], P["k"], P["lam"], P["w"]
    assert (P["v"], k, lam) == (2718, 286, 30) and w == 9 * 151
    ker = w // (3 * p)          # 3
    Gp = Gamma([p])
    # all 2-invariant Y on Z_151 with YY* = 256, sum 16 (no bound beyond |y| <= 16, which YY*(0) = 256 forces)
    WW, nc = all_invariant(Gp, n, 0, R, -R, R)
    print(f"Z_{p}: 2-invariant Y with YY* = {n}, sum {R}: {len(WW)} (candidates {nc})")
    for Y in WW:
        ac = Gp.autocorr_brute(Y); assert ac[0] == n and not np.any(ac[1:])
    # W on Z_453: P_W, Q_W in WW (sum Q_W = +16 is forced: 3*sum V = 16 - sum Q)
    Wsol = split_solutions(p, n, R, -ker, ker, WW, WW)
    print(f"W on Z_3 x Z_{p} with |W| <= {ker}: {len(Wsol)}")
    # X on Z_453: P_X = contraction to Z_151: P_X P_X* = n + 540*Z_151, sum 286; P_X = 2 - Y with Y in WW
    mu = 2 * lam * ker                      # 180
    assert k * k == n + mu * 3 * p
    c = 2
    assert k - c * p == -R and (n + 3 * mu) - 2 * c * k + c * c * p == n       # so (c - P_X) lies in WW
    PX = [tuple(c - y for y in Y) for Y in WW]
    for Px in PX[:5]:
        ac = Gp.autocorr_brute(Px); assert ac[0] == n + 3 * mu and np.all(ac[1:] == 3 * mu)
    # cross-check: the direct enumeration of P_X (rlib) gives the same set when bounded to [0, 18]
    PXd, _ = all_invariant(Gp, n, 3 * mu, k, 0, 2 * 9)
    assert sorted(PXd) == sorted(x for x in PX if min(x) >= 0 and max(x) <= 18)
    print(f"contractions P_X on Z_{p} within [0,18]: {len(PXd)} (of {len(PX)} without the bound)")
    Xsol = split_solutions(p, n, k, 0, 2 * ker, PX, WW)
    print(f"X on Z_3 x Z_{p} with 0 <= X <= {2*ker}: {len(Xsol)}")
    Xsol_nobound = split_solutions(p, n, k, -10**9, 10**9, PX, WW)
    print(f"   (X without any bound: {len(Xsol_nobound)}; W without any bound: {len(split_solutions(p, n, R, -10**9, 10**9, WW, WW))})")
    # brute-force verification of everything found, on the group Z_3 x Z_151 itself
    G = Gamma([3, p])
    for (U, V) in Wsol:
        ac = G.autocorr_brute(to_gamma(G, Gp, U, V)); assert ac[0] == n and not np.any(ac[1:])
    for (U, V) in Xsol_nobound:
        ac = G.autocorr_brute(to_gamma(G, Gp, U, V)); assert ac[0] == n + mu and np.all(ac[1:] == mu)
    # pairs
    pairs = 0
    for (UW, VW) in Wsol:
        for (UX, VX) in Xsol:
            fw = UW + VW; fx = UX + VX
            if any((x - y) % 2 for x, y in zip(fx, fw)): continue
            a = [(x + y) // 2 for x, y in zip(fx, fw)]; b = [(x - y) // 2 for x, y in zip(fx, fw)]
            if min(a) < 0 or min(b) < 0 or max(a) > ker or max(b) > ker: continue
            pairs += 1
    print(f"pairs (a, b) on Z_453 for (2718,286,30): {pairs}")
