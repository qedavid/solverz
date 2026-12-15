"""H93: exhaustive check (no multiplier, no theory) of small rows the a = 1 inertia rule kills:
N34 SDS(21,9,2) and N36 SDS(21,16,9) on Z_21 (n = 7 = p, K = Z_3). s fixes #minus; translate one minus to 0
(s > 0 WLOG by D -> -D). Every candidate tested by exact autocorrelation."""
import itertools, numpy as np, math
def run(v, k, lam):
    n = k - lam; s = math.isqrt(n + lam * v); assert s * s == n + lam * v
    P = (k + s) // 2; M = k - P
    others = list(range(1, v)); cnt = 0; found = 0
    for mins in itertools.combinations(others, M - 1):
        rest = [x for x in others if x not in mins]
        for pl in itertools.combinations(rest, P):
            D = np.zeros(v, dtype=np.int64); D[0] = -1; D[list(mins)] = -1; D[list(pl)] = 1
            A = np.rint(np.fft.ifft(np.abs(np.fft.fft(D)) ** 2).real).astype(np.int64)
            cnt += 1
            if A[0] == k and (A[1:] == lam).all(): found += 1
    print(f'SDS({v},{k},{lam}) on Z_{v}: P={P} M={M}, candidates {cnt}, sets found {found}')
run(21, 9, 2); run(21, 16, 9)
# positive control of the harness: Paley-like SDS(7,6,-1)? n = 7, s^2 = 7 - 7 = 0: s = 0
run(7, 6, -1)
