"""Case (a) of Angle 1 (a t-fixed D on G = U x Z11, box 1), independent of the ideator's characters: the contraction A_D of D
to U contracts to A_W on U/<h0>, and A_W is the contraction of some t-fixed W on U/<h0> x Z11 (a1_engine's list). Lift A_W to
A_D with A_D(u) = 0, +-1 mod 5 and |A_D| <= 11, keep A_D with A_D A_D* = n delta + 11 lam U, then decompose and search delta (B = 1)."""
import sys, math, itertools, time
import numpy as np
import a1_engine as E
def run(name, v, k, lam, U, h0):
    n = k - lam; s = math.isqrt(n + lam * v); q, h = 11, 5
    els, add, _ = E.group(U); N = len(els)
    Ub = tuple(d // 2 if (hi and d > 1) else d for d, hi in zip(U, h0))   # only valid when h0 is the involution of one cyclic factor
    # quotient map u -> ubar
    def red(u): return tuple(x % (d // 2) if hi else x for x, d, hi in zip(u, U, h0))
    eb, addb, _ = E.group(Ub); ixb = {e: i for i, e in enumerate(eb)}
    # all t-fixed W on the quotient (box 2) and their contractions A_W
    As_W = E.list_A(len(eb), addb, s, 2, n, 2 * lam, True)
    AW_ok = []
    for A in As_W:   # keep A_W that carry at least one W (reuse the engine's decomposition + delta search)
        cands = [[(w0, (int(a) - w0) // h) for w0 in range(-2, 3) if (int(a) - w0) % h == 0 and abs((int(a) - w0) // h) <= 4] for a in A]
        hit = False
        for dec in itertools.product(*cands):
            w0 = np.array([c[0] for c in dec]); sig = np.array([c[1] for c in dec]); R = 2 * w0 - sig
            T = -E.acorr(R, R, addb); T[0] += 4 * n
            if np.any(T % q) or T[0] < 0: continue
            if E.list_delta(len(eb), addb, R, sig, 2, T // q): hit = True; break
        if hit: AW_ok.append(A)
    vals = [x for x in range(-11, 12) if min(x % 5, 5 - x % 5) <= 1]
    fib = {}
    for i, u in enumerate(els): fib.setdefault(ixb[red(u)], []).append(i)
    AD = []
    for A in AW_ok:
        opts = []
        for j in range(len(eb)):
            i1, i2 = fib[j]
            opts.append([(a, int(A[j]) - a) for a in vals if (int(A[j]) - a) in vals])
        for ch in itertools.product(*opts):
            ad = np.zeros(N, dtype=np.int64)
            for j, (a, b) in enumerate(ch): ad[fib[j][0]] = a; ad[fib[j][1]] = b
            if int((ad * ad).sum()) != n + 11 * lam: continue
            c = E.acorr(ad, ad, add)
            if c[0] == n + 11 * lam and np.all(c[1:] == 11 * lam): AD.append(ad)
    sols = 0
    for A in AD:
        cands = [[(w0, (int(a) - w0) // h) for w0 in range(-1, 2) if (int(a) - w0) % h == 0 and abs((int(a) - w0) // h) <= 2] for a in A]
        for dec in itertools.product(*cands):
            w0 = np.array([c[0] for c in dec]); sig = np.array([c[1] for c in dec]); R = 2 * w0 - sig
            T = -E.acorr(R, R, add); T[0] += 4 * n
            if np.any(T % q) or T[0] < 0: continue
            sols += len(E.list_delta(N, add, R, sig, 1, T // q))
    print(name, 'U', U, 'h0', h0, 'A_W carrying a W:', len(AW_ok), 'of', len(As_W), '; admissible A_D on U:', len(AD), '; t-fixed D:', sols, flush=True)
if __name__ == '__main__':
    t0 = time.time()
    run('N7390', 176, 106, 6, (2, 8), (1, 0)); run('N7410', 176, 116, 16, (2, 8), (1, 0)); run('N7389', 176, 106, 6, (2, 2, 4), (0, 0, 1))
    print(f'{time.time() - t0:.0f}s')
