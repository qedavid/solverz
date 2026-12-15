"""Case I at p = 3, independent of A7: F on Z_3 x Z_r fixed by (j, w) -> (j, t w), |F| <= c, autocorrelation
n[g=0] + lam c. Split: channel y_w = (0, a, b) = lines minus line 0 (exact channel identity in Z[zeta_3]), then
line 0 per orbit, then F_V's autocorrelation n[h=0] + 3 lam c and sum = +-s (k-count only reported)."""
import sys, math, itertools
import numpy as np
from common_ref import rows, tan_units

def solve(v, k, lam, r, cap=5_000_000):
    p = 3; n = k - lam; c = v // (p * r); s = math.isqrt(k + lam * (v - 1))
    ts = sorted({T % r for T in tan_units(p, r, n)})
    orbs = [[0]]; seen = {0}
    for w in range(1, r):
        if w not in seen:
            o = sorted({w * t % r for t in ts}); orbs.append(o); seen |= set(o)
    B = 2 * c
    hexa = [(a, b) for a in range(-B, B + 1) for b in range(-B, B + 1) if max(0, a, b) - min(0, a, b) <= B]
    byN = {}
    for a, b in hexa: byN.setdefault(a * a - a * b + b * b, []).append((a, b))
    chans = []; leaves = 0
    def rec(i, rem, acc):
        nonlocal leaves
        if i == len(orbs):
            if rem == 0:
                leaves += 1
                Y = np.zeros((r, 3), dtype=np.int64)
                for o, (a, b) in zip(orbs, acc):
                    for w in o: Y[w] = (0, a, b)
                for h in range(r):
                    Yh = np.roll(Y, -h, axis=0)
                    cs = [int((Y * np.roll(Yh, d, axis=1)).sum()) for d in range(3)]
                    if h == 0: cs[0] -= n
                    if not (cs[0] == cs[1] == cs[2]): return
                chans.append(list(acc))
            return
        if leaves > cap: return
        for N, pts in byN.items():
            if len(orbs[i]) * N <= rem:
                for pt in pts:
                    acc.append(pt); rec(i + 1, rem - len(orbs[i]) * N, acc); acc.pop()
    rec(0, n, [])
    sols = []
    for ch in chans:
        opts = [[l for l in range(-c, c + 1) if all(-c <= l + d <= c for d in ab)] for ab in ch]
        for l0 in itertools.product(*opts):
            FV = [0] * r
            for o, l, (a, b) in zip(orbs, l0, ch):
                for w in o: FV[w] = 3 * l + a + b
            if abs(sum(FV)) != s: continue
            if all(sum(FV[w] * FV[(w + h) % r] for w in range(r)) == (n if h == 0 else 0) + 3 * lam * c for h in range(r)):
                sols.append((ch, l0))
    return dict(ts=ts, orbits=len(orbs), leaves=leaves, capped=leaves > cap, channels=len(chans), F=len(sols), ex=sols[:1])

if __name__ == "__main__":
    R = rows()
    for i in sys.argv[1:]:
        x = R[i]; r = int(sys.argv[0:1] and [q for q in [13, 23, 47, 59, 7, 5, 19, 11, 17, 29, 31, 37, 41, 43] if x["v"] % q == 0 and q != 3][0])
        print(i, (x["v"], x["k"], x["lam"]), "r", r, solve(x["v"], x["k"], x["lam"], r), flush=True)
