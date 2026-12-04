import sys, time, itertools
import numpy as np
import join as J, spec4 as spec
# brute-force control: all alpha in Z[zeta_M] with small coefficients and alpha conj(alpha) = n
def brute(M, n, B):
    R = spec.Cyc.get(M); out = set()
    G = R.G.astype(np.int64)
    for c in itertools.product(range(-B, B + 1), repeat=R.d):
        a = np.array(c, dtype=np.int64)
        if a @ G @ a != R.d * n: continue
        pr = R.mul(a, R.conj(a))
        if pr[0] == n and not any(pr[1:]): out.add(tuple(c))
    return out
for M, n, B in [(7, 2, 2), (7, 4, 2), (7, 8, 3), (9, 3, 2), (9, 9, 3), (5, 5, 3), (5, 11, 3), (8, 2, 2), (8, 9, 3), (12, 4, 2), (12, 13, 4), (15, 4, 1), (15, 16, 2), (16, 2, 1), (20, 5, 1), (21, 7, 1), (13, 3, 1), (11, 4, 1), (11, 3, 1), (24, 9, 1), (7, 14, 3), (3, 7, 4), (4, 25, 6), (15, 31, 2)]:
    st = {}
    t0 = time.time(); S = spec.full_solutions(M, n, time.time() + 60, st); t1 = time.time() - t0
    S = {tuple(int(x) for x in a) for a in S}
    Bs = brute(M, n, B)
    inbox = {a for a in S if max(abs(x) for x in a) <= B}
    print(M, n, len(S), 'brute', len(Bs), 'OK' if inbox == Bs else 'DIFF', round(t1, 2), st.get('full'), flush=True)
