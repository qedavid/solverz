"""R137 engine A: the whole quotient contraction W on Z11^2, by characters (no line lists, no tomography).

W = contraction of D onto Z11 x Z11 (c = 3 per fibre). After one translate W is fixed by h -> 3h (C10 on the
quotient: 121 coprime to n = 279; 3 = 3^1 = 31^3 mod 11), so W = w0 [0] + sum_m (u_m Q_m + v_m N_m), where
Q_m, N_m are the square and non-square multiples of the direction d_m of line m (12 lines). Needs:
|w0|, |u_m|, |v_m| <= c; sum W = s (after negation s >= 0); |chi(W)|^2 = n for every chi != 1.
For chi_xi with xi orthogonal to d_m0:  chi(W) = X + i sqrt(11)/2 * T  with
  X = w0 + 5 S_m0 - (sum S - S_m0)/2,  T = sum_{m != m0} eps(m0, m) (u_m - v_m),
  S_m = u_m + v_m, eps(m0, m) = Legendre(det(d_m0, d_m)) (12 x 12 skew conference matrix E, E E^T = 11 I).
So (2X)^2 + 11 T^2 = 4n fixes |T_m0| from S_m0; then (u - v) = E^T T / 11 must be integral and in range.
Exhaustive over all S-vectors and all sign patterns of T; survivors re-checked by exact autocorrelation.
Validated: (i) the formula against a numeric DFT on random W; (ii) positive control SDS(121, 120, -1) (c = 1,
s = 0, n = 121): every balanced +-1 assignment to the 12 lines is one, so exactly C(12, 6) = 924 must appear.
"""
import itertools, cmath, random, functools
print = functools.partial(print, flush=True)
from math import comb, isqrt
import numpy as np

p = 11
QR = {(i * i) % p for i in range(1, p)}
def leg(a):
    a %= p
    return 0 if a == 0 else (1 if a in QR else -1)
D = [(1, m) for m in range(p)] + [(0, 1)]
E = np.array([[leg(D[a][0] * D[b][1] - D[a][1] * D[b][0]) for b in range(12)] for a in range(12)], dtype=np.int64)
assert (E @ E.T == 11 * np.eye(12, dtype=np.int64)).all() and (E.T == -E).all()

def build(w0, u, v):
    W = {}
    for x in range(p):
        for y in range(p): W[(x, y)] = 0
    W[(0, 0)] = w0
    for m, (a, b) in enumerate(D):
        for r in range(1, p):
            W[((r * a) % p, (r * b) % p)] = u[m] if r in QR else v[m]
    return W

def autocorr(W):
    return {g: sum(W[h] * W[((h[0] + g[0]) % p, (h[1] + g[1]) % p)] for h in W) for g in W}

# (i) formula check against a numeric DFT
eta0 = sum(cmath.exp(2j * cmath.pi * r / p) for r in QR)
assert abs(eta0 - complex(-0.5, 11 ** 0.5 / 2)) < 1e-9
rng = random.Random(1370)
for _ in range(20):
    w0 = rng.randint(-3, 3); u = [rng.randint(-3, 3) for _ in range(12)]; v = [rng.randint(-3, 3) for _ in range(12)]
    W = build(w0, u, v); S = [u[m] + v[m] for m in range(12)]; d = [u[m] - v[m] for m in range(12)]
    for xi in W:
        if xi == (0, 0): continue
        val = sum(W[g] * cmath.exp(2j * cmath.pi * (xi[0] * g[0] + xi[1] * g[1]) / p) for g in W)
        m0 = next(m for m in range(12) if (xi[0] * D[m][0] + xi[1] * D[m][1]) % p == 0)
        twoX = 2 * w0 + 10 * S[m0] - (sum(S) - S[m0])
        T = sum(leg(xi[0] * D[m][0] + xi[1] * D[m][1]) * d[m] for m in range(12) if m != m0)
        assert abs(abs(val) ** 2 - (twoX ** 2 + 11 * T ** 2) / 4) < 1e-6
print("formula |chi(W)|^2 = ((2X)^2 + 11 T^2)/4 agrees with the DFT on 20 random W x 120 characters")

def search(n, s, c, verify_lam):
    sols = []
    for w0 in range(-c, c + 1):
        if (s - w0) % 5: continue
        tot = (s - w0) // 5
        tau = {}
        for S in range(-2 * c, 2 * c + 1):
            q = 4 * n - (2 * w0 - tot + 11 * S) ** 2
            if q >= 0 and q % 11 == 0 and isqrt(q // 11) ** 2 == q // 11: tau[S] = isqrt(q // 11)
        allowed = sorted(tau)
        print(f"  w0 = {w0}: sum S = {tot}, allowed S_m -> |T_m| = {tau}")
        nS = 0
        def rec(pref, left, rem):
            nonlocal nS
            if left == 0:
                if rem == 0: yield tuple(pref)
                return
            for S in allowed:
                if min(allowed) * (left - 1) <= rem - S <= max(allowed) * (left - 1):
                    yield from rec(pref + [S], left - 1, rem - S)
        signs_all = {}
        for Svec in rec([], 12, tot):
            nS += 1
            t = np.array([tau[S] for S in Svec], dtype=np.int64)
            nz = int((t != 0).sum())
            if nz not in signs_all:
                signs_all[nz] = np.array(list(itertools.product((1, -1), repeat=nz)), dtype=np.int64).reshape(2 ** nz, nz)
            sg = np.ones((signs_all[nz].shape[0], 12), dtype=np.int64)
            sg[:, t != 0] = signs_all[nz]
            T = sg * t                      # every sign pattern of T, one per row
            dd = T @ E                      # row form of E^T T
            ok = ~(dd % 11).any(axis=1)
            dd = dd[ok] // 11
            Sv = np.array(Svec, dtype=np.int64)
            ok = ~((Sv + dd) % 2).any(axis=1)
            dd = dd[ok]
            u = (Sv + dd) // 2; v = (Sv - dd) // 2
            ok = (np.abs(u).max(axis=1, initial=0) <= c) & (np.abs(v).max(axis=1, initial=0) <= c)
            for i in np.nonzero(ok)[0]:
                sols.append((w0, tuple(int(a) for a in u[i]), tuple(int(a) for a in v[i])))
        print(f"  w0 = {w0}: {nS} S-vectors searched")
    good = 0
    for (w0, u, v) in sols:
        A = autocorr(build(w0, u, v))
        off = {A[g] for g in A if g != (0, 0)}
        if off == {verify_lam} and A[(0, 0)] - verify_lam == n and sum(build(w0, u, v).values()) == s: good += 1
    return sols, good

print("control SDS(121, 120, -1), c = 1, s = 0:")
sols, good = search(121, 0, 1, -1)
print(f"  found {len(sols)} W, exact autocorrelation check passes on {good}; expected C(12,6) = {comb(12, 6)}")
print("N36257: SDS(363, 333, 54) -> Z11^2, c = 3, s = 141, n = 279, lambda c = 162:")
sols, good = search(279, 141, 3, 162)
print(f"  found {len(sols)} W, exact autocorrelation check passes on {good}")
print("verdict:", "no W: KILLED" if not sols else sols[:5])
