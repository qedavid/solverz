"""Independent join on a quotient Z4 x Z2 of U, V = Z_q cyclic. Channels: Y00 (contraction, centred at 0, sum s/2 > 0),
real Y20, Y01, Y21 (all signs, translates), order-4 Y10, Y11 (all units, translates).
W(i,j) = (R(i mod 2, j) + 2Re(i^i Y10) + 2(-1)^j Re(i^i Y11)) / 4, R = Y00 + (-1)^i Y20 + (-1)^j Y01 + (-1)^(i+j) Y21.
Tests: W integral, |W| <= |U|/8, sum |W| <= k. No symmetry beyond s > 0 and Y00's centre.
Usage: angle2.py q p m nU k lam [maxsol]"""
import sys, math, itertools, collections
import numpy as np
from angle1 import orbits, orbit_vectors, L0_list, L1_list, autoc
def gauss_list(q, p, m, B):
    gen = lambda g: {pow(g, j, q) for j in range(4 * q)}
    T = {t for t in gen(2) & {pow(p, j, q) for j in range(1, 4 * q) if pow(p, j, 4) == 1}}
    seen = set(); orbs = []
    for x in range(1, q):
        if x in seen: continue
        o = sorted({x * t % q for t in T}); seen |= set(o); orbs.append(o)
    allorb = [[0]] + orbs
    # Gaussian coefficient per orbit, sum |c|^2 |orb| = m^2
    gs = [(a, b) for a in range(-B, B + 1) for b in range(-B, B + 1)]
    out = []
    def rec(i, cur, rem):
        if i == len(allorb):
            if rem: return
            A = np.zeros(q, dtype=np.int64); Bv = np.zeros(q, dtype=np.int64)
            for o, (a, b) in zip(allorb, cur): A[o] = a; Bv[o] = b
            # Y Y* = m^2 delta: sum_x Y(x) conj Y(x+g) = 0 for g != 0 (real and imaginary parts)
            ok = True
            for g in range(1, q):
                A2, B2 = np.roll(A, -g), np.roll(Bv, -g)
                if int((A * A2 + Bv * B2).sum()) != 0 or int((Bv * A2 - A * B2).sum()) != 0: ok = False; break
            if ok: out.append((A, Bv))
            return
        sz = len(allorb[i])
        for a, b in gs:
            nn = (a * a + b * b) * sz
            if nn <= rem: cur.append((a, b)); rec(i + 1, cur, rem - nn); cur.pop()
    rec(0, [], m * m)
    T4 = {}
    for A, Bv in out:
        for c in range(q):
            A2, B2 = np.roll(A, c), np.roll(Bv, c); T4[A2.tobytes() + B2.tobytes()] = (A2, B2)
    return sorted(T), orbs, out, list(T4.values())
def run(q, p, m, nU, k, lam, maxsol=1, Y0only=None):
    v = nU * q; s = math.isqrt(4 * m * m + lam * v); assert s * s == 4 * m * m + lam * v
    c = nU // 8; mu = lam * nU // 4
    L0 = L0_list(q, p, m, s // 2, mu, nU // 2)
    if Y0only is not None: L0 = [Y for Y in L0 if (Y == Y0only).all()]
    base, T = L1_list(q, p, m)
    Td = {}
    for Y in T: Td[Y.tobytes()] = Y; Td[(-Y).tobytes()] = -Y
    T = list(Td.values())
    Tg, orbs4, base4, T4 = gauss_list(q, p, m, nU // 4)
    bycls = collections.defaultdict(list)
    for Y in T: bycls[(Y % 2).tobytes()].append(Y)
    # order-4 buckets by (A mod 2, B mod 2)
    b4 = collections.defaultdict(list)
    for A, B in T4: b4[(A % 2).tobytes() + (B % 2).tobytes()].append((A, B))
    sols = 0; real_ok = 0; checks = 0
    for Y00 in L0:
        for Y20 in bycls.get((Y00 % 2).tobytes(), []):  # Y00 = Y20 mod 2
            for Y01 in T:
                for Y21 in bycls.get((Y01 % 2).tobytes(), []):  # Y01 = Y21 mod 2
                    R = {(a, b): Y00 + (-1) ** a * Y20 + (-1) ** b * Y01 + (-1) ** (a + b) * Y21 for a in (0, 1) for b in (0, 1)}
                    if any((R[x] % 2).any() for x in R): continue
                    if any((np.abs(R[x]) > 4 * c).any() for x in R): continue  # Klein box |R/2| <= 2c
                    real_ok += 1
                    ta = (R[(0, 0)] // 2) % 2; tb = (R[(1, 0)] // 2) % 2
                    for A1, B1 in T4:
                        key = ((ta - A1) % 2).tobytes() + ((tb - B1) % 2).tobytes()
                        for A2, B2 in b4.get(key, []):
                            checks += 1
                            Ws = []
                            good = True
                            for j in (0, 1):
                                sg = (-1) ** j
                                for i, Cv in ((0, 2 * (A1 + sg * A2)), (1, -2 * (B1 + sg * B2)), (2, -2 * (A1 + sg * A2)), (3, 2 * (B1 + sg * B2))):
                                    S = R[(i % 2, j)] + Cv
                                    if (S % 4).any() or (np.abs(S) > 4 * c).any(): good = False; break
                                    Ws.append(S // 4)
                                if not good: break
                            if good and sum(int(np.abs(w).sum()) for w in Ws) <= k:
                                sols += 1
                                if sols >= maxsol: return dict(alive=True, L0=len(L0), T=len(T), T4=len(T4), real=real_ok, checks=checks, Tg=Tg, W=Ws)
    return dict(alive=False, L0=len(L0), T=len(T), T4=len(T4), real=real_ok, checks=checks, Tg=Tg)
if __name__ == '__main__':
    a = [int(x) for x in sys.argv[1:7]]
    r = run(*a, maxsol=int(sys.argv[7]) if len(sys.argv) > 7 else 1)
    r.pop('W', None); print(sys.argv[1:], r, flush=True)
