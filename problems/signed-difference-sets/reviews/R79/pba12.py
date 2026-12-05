# Local search (capped) for a +-1 perfect array on Z12 x Z12 (= Z3^2 x Z4^2, n = 144, n' = 16, 3 s.c. mod 4): a candidate
# non-product control. Incremental autocorrelation updates; stops after the time cap.
import numpy as np, time, sys, itertools
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 0)
cap = float(sys.argv[2]) if len(sys.argv) > 2 else 120
grp = (12, 12); el = list(itertools.product(range(12), range(12))); v = len(el)
idx = {x: i for i, x in enumerate(el)}
T = np.array([[idx[((x[0] + g[0]) % 12, (x[1] + g[1]) % 12)] for g in el] for x in el])   # T[x,g] = x+g
Tn = np.array([[idx[((x[0] - g[0]) % 12, (x[1] - g[1]) % 12)] for g in el] for x in el])  # x-g
t0 = time.time(); best = None
while time.time() - t0 < cap:
    D = rng.choice([-1, 1], size=v)
    C = np.array([int(np.dot(D, D[T[:, g]])) for g in range(v)]); C[0] = 0
    cost = int((C * C).sum()); temp = 40.0
    for step in range(400000):
        x = rng.integers(v)
        dC = -2 * D[x] * (D[T[x]] + D[Tn[x]]); dC[0] = 0
        # for g with x+g == x-g the formula counts both summands correctly
        nC = C + dC; nc = int((nC * nC).sum())
        if nc <= cost or rng.random() < np.exp((cost - nc) / temp):
            D[x] = -D[x]; C = nC; cost = nc
        temp = max(2.0, temp * 0.99997)
        if cost == 0:
            print("FOUND", time.time() - t0); np.save("pba12.npy", D); sys.exit(0)
        if time.time() - t0 > cap: break
    best = cost if best is None else min(best, cost)
print("not found; best cost", best)
