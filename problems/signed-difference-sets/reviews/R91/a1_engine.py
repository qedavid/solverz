"""Independent engine for Angle 1 on V = Z11 (no characters, no norm lists): all t-fixed W on Ubar x Z11 (t generating the
squares), |W| <= B, W W^(-1) = n delta + lam B Gbar, sum s > 0. Steps: A = contraction to Ubar by integer DFS; per entry
w0 = A mod 5 in [-B, B], sig = wQ + wN; R = 2 w0 - sig; delta = wQ - wN by DFS with sum of squares (4n - RR*(0))/11;
every final W rebuilt on Ubar x Z11 and its autocorrelation checked exactly."""
import sys, math, itertools, time
import numpy as np
q = 11; Qs = [1, 3, 4, 5, 9]; Ns = [2, 6, 7, 8, 10]; h = 5
def group(Ub):
    E = list(itertools.product(*[range(d) for d in Ub])); ix = {e: i for i, e in enumerate(E)}
    add = np.array([[ix[tuple((a + b) % d for a, b, d in zip(x, y, Ub))] for y in E] for x in E])
    neg = np.array([ix[tuple((-a) % d for a, d in zip(x, Ub))] for x in E])
    return E, add, neg
def acorr(a, b, add):   # c[g] = sum_x a[x] b[x+g]
    N = len(a); c = np.zeros(N, dtype=np.int64)
    for g in range(N): c[g] = int(np.dot(a, b[add[:, g]]))
    return c
def list_A(N, add, s, B, n, mu, resid):
    tot = n + mu * q; out = []; vals = [x for x in range(-B * q, B * q + 1) if (not resid) or min(x % h, h - x % h) <= B]
    cur = [0] * N
    def rec(i, sl, ql):
        r = N - i
        if r == 0:
            if sl == 0 and ql == 0:
                a = np.array(cur, dtype=np.int64); c = acorr(a, a, add)
                if c[0] == tot and np.all(c[1:] == mu * q): out.append(a)
            return
        for x in vals:
            q2 = ql - x * x
            if q2 < 0: continue
            s2 = sl - x
            if s2 * s2 > (r - 1) * q2: continue
            cur[i] = x; rec(i + 1, s2, q2)
    rec(0, s, tot); return out
def list_delta(N, add, R, sig, B, T):
    out = []; cur = [0] * N
    opts = [[d for d in range(-2 * B, 2 * B + 1) if (d - sig[u]) % 2 == 0 and abs(sig[u] + d) <= 2 * B and abs(sig[u] - d) <= 2 * B] for u in range(N)]
    def rec(i, ql):
        if i == N:
            if ql == 0:
                d = np.array(cur, dtype=np.int64)
                if np.array_equal(acorr(d, d, add), T) and np.array_equal(acorr(d, R, add), acorr(R, d, add)): out.append(d)
            return
        for d in opts[i]:
            if d * d <= ql: cur[i] = d; rec(i + 1, ql - d * d)
    rec(0, int(T[0])); return out
def solve(Ub, B, n, lam, v):
    E, add, neg = group(Ub); N = len(E); s = math.isqrt(n + lam * v); assert s * s == n + lam * v
    mu = lam * B; As = list_A(N, add, s, B, n, mu, True); sols = []
    for A in As:
        cands = [[(w0, (int(a) - w0) // h) for w0 in range(-B, B + 1) if (int(a) - w0) % h == 0 and abs((int(a) - w0) // h) <= 2 * B] for a in A]
        for dec in itertools.product(*cands):
            w0 = np.array([c[0] for c in dec]); sig = np.array([c[1] for c in dec]); R = 2 * w0 - sig
            T = -acorr(R, R, add); T[0] += 4 * n
            if np.any(T % q) or T[0] < 0: continue
            T //= q
            for d in list_delta(N, add, R, sig, B, T):
                sols.append((w0, (sig + d) // 2, (sig - d) // 2))
    # exact verification on Ubar x Z11
    for w0, wq, wn in sols:
        W = np.zeros((N, q), dtype=np.int64); W[:, 0] = w0; W[:, Qs] = wq[:, None]; W[:, Ns] = wn[:, None]
        assert np.abs(W).max() <= B and W.sum() == s
        for gu in range(N):
            for gx in range(q):
                val = int(sum(np.dot(W[u], np.roll(W[add[u, gu]], -gx)) for u in range(N)))
                assert val == (n + mu if (gu == 0 and gx == 0) else mu), 'verification failed'
    par = [x for x in sols if np.all((x[0] - x[1]) % 2 == 0) and np.all((x[0] - x[2]) % 2 == 0)]
    return len(As), len(sols), len(par)
if __name__ == '__main__':
    # args: name v k lam B Ub(comma) ...
    a = sys.argv; name, v, k, lam, B = a[1], *map(int, a[2:6])
    for Ub in a[6:]:
        t0 = time.time(); Ubt = tuple(map(int, Ub.split(',')))
        nA, ns, npar = solve(Ubt, B, k - lam, lam, v)
        print(name, 'Ubar', Ubt, 'B', B, 'A', nA, 'W', ns, 'constant-parity W', npar, f'{time.time() - t0:.0f}s', flush=True)
