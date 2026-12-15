"""Control for Angle 1 (P2-P4) on actual integral solutions: G = Z2 x Z4 x Z11, n = 36 (m = 3, p = 3), t = 9 (= 1 mod 4,
a square mod 11). All integer D (no box) with D D^(-1) = n + lam G, normalised so the trivial channel is t-fixed about 0 (C9).
Real channels: every integer Y on Z11 with Y Y* = 9 delta (no multiplier assumed). Complex channels: Y in Z[i][Z11] fixed by
x -> 9(x - c) + c (C82), Y Y* = 9 delta. Then: centres of all channels; P3 pattern; P4 parity."""
import itertools, sys
import numpy as np
q, t, n = 11, 9, 36
Qs = sorted({(x * x) % q for x in range(1, q)}); Ns = [x for x in range(1, q) if x not in Qs]
def acorr(Y):  # complex/int autocorrelation sum_x Y(x) conj(Y(x+g))
    return np.array([np.sum(Y * np.conj(np.roll(Y, -g))) for g in range(q)])
def centre(Y):
    cs = [c for c in range(q) if all(Y[(c + t * (x - c)) % q] == Y[x] for x in range(q))]
    return cs
# real Y: all integer vectors with sum of squares 9 and flat autocorrelation
real = []
def rec(i, cur, rem):
    if i == q:
        if rem == 0:
            Y = np.array(cur)
            if np.all(acorr(Y)[1:] == 0): real.append(Y)
        return
    for v in range(-3, 4):
        if v * v <= rem: cur.append(v); rec(i + 1, cur, rem - v * v); cur.pop()
rec(0, [], 9)
print('real Y list', len(real), 'non-t-fixed:', sum(1 for Y in real if not centre(Y)))
# complex Y, t-fixed about c
gi = [a + 1j * b for a in range(-3, 4) for b in range(-3, 4)]
cpx = []
for al in gi:
    for be in gi:
        for ga in gi:
            if abs(al) ** 2 + 5 * abs(be) ** 2 + 5 * abs(ga) ** 2 != 9: continue
            Y0 = np.zeros(q, dtype=complex); Y0[0] = al
            for x in Qs: Y0[x] = be
            for x in Ns: Y0[x] = ga
            if np.allclose(acorr(Y0)[1:], 0):
                for c in range(q): cpx.append(np.roll(Y0, c))
print('complex Y list (with translates)', len(cpx))
def run(lam):
    v = 8 * q; s2 = n + lam * v; s = int(round(s2 ** 0.5)); assert s * s == s2
    # trivial channel X1 fixed about 0: (a, b, c) with a + 5b + 5c = s, autocorr n + 8 lam
    X1s = []
    for a in range(-40, 41):
        for b in range(-10, 11):
            for c in range(-10, 11):
                if a + 5 * b + 5 * c != s: continue
                X = np.zeros(q, dtype=np.int64); X[0] = a; X[Qs] = b; X[Ns] = c
                ac = acorr(X).real.round().astype(np.int64)
                if ac[0] == n + 8 * lam and np.all(ac[1:] == 8 * lam): X1s.append(X)
    print('lam', lam, 's', s, 'trivial channels', len(X1s))
    U = [(u1, u2) for u1 in range(2) for u2 in range(4)]
    tau = lambda a, u: (-1) ** (a[0] * u[0]) * (1j) ** (a[1] * u[1])
    R = np.array(real) * 2  # X = 2Y
    sols = []
    # stage 1: real channels (0,0),(1,0),(0,2),(1,2) -> contraction D2 on (Z2 x Z2) x Z11 must be integral: (1/4) sum tau(u) X_tau
    for X1 in X1s:
        for i1, Xa in enumerate(R):
            # partial sums mod 4 pruning would be faster; sizes are small enough for brute force in numpy over the last two
            for Xb in R:
                base = np.array([[X1[x] + (-1) ** u1 * Xa[x] + (-1) ** u2 * Xb[x] for x in range(q)] for u1 in range(2) for u2 in range(2)])
                # add Xc with sign (-1)^(u1+u2)
                sg = np.array([(-1) ** (u1 + u2) for u1 in range(2) for u2 in range(2)])
                S = base[None, :, :] + sg[None, :, None] * R[:, None, :]
                ok = np.all(S % 4 == 0, axis=(1, 2))
                for ic in np.nonzero(ok)[0]:
                    sols.append((X1, Xa, Xb, R[ic]))
    print('  stage-1 real joins', len(sols))
    C = np.array(cpx) * 2
    full = []
    for (X1, Xa, Xb, Xc) in sols:
        realpart = {}
        for (u1, u2) in U:
            realpart[(u1, u2)] = X1 + (-1) ** u1 * Xa + (-1) ** (u2 // 1 * 0 + (u2 % 2) * 0 + (u2 // 2) * 0 + u2) * 0  # placeholder
        # explicit: real characters (a1,a2) with a2 in {0,2}: tau(u) = (-1)^(a1 u1) (-1)^(a2/2 u2)
        Rsum = np.array([X1 + (-1) ** u1 * Xa + (-1) ** u2 * Xb + (-1) ** (u1 + u2) * Xc for (u1, u2) in U])
        # complex chars (0,1),(1,1) with conjugates (0,3),(1,3): contribution 2 Re(conj(tau(u)) X)
        # 8 D(u) = Rsum(u) + 2 Re(conj tau_(0,1)(u) X01) + 2 Re(conj tau_(1,1)(u) X11)
        t01 = np.array([np.conj(tau((0, 1), u)) for u in U]); t11 = np.array([np.conj(tau((1, 1), u)) for u in U])
        P01 = 2 * np.real(t01[None, :, None] * C[:, None, :])   # [i, u, x]
        P11 = 2 * np.real(t11[None, :, None] * C[:, None, :])
        P01 = np.rint(P01).astype(np.int64); P11 = np.rint(P11).astype(np.int64)
        for i in range(len(C)):
            S = Rsum[None, :, :] + P01[i][None, :, :] + P11
            ok = np.all(S % 8 == 0, axis=(1, 2))
            for j in np.nonzero(ok)[0]:
                D = S[j] // 8
                full.append((D, [X1, Xa, Xb, Xc, C[i], C[j]]))
    print('  integral D', len(full))
    # verify autocorrelation of D on G exactly, then centres
    G = [(u1, u2, x) for (u1, u2) in U for x in range(q)]
    viol = 0; two = 0; pattern = {}
    for D, chans in full:
        Df = {(u[0], u[1], x): int(D[i][x]) for i, u in enumerate(U) for x in range(q)}
        for g in [(0, 0, 1), (1, 0, 0), (0, 1, 0), (1, 1, 3), (0, 2, 5)]:
            ac = sum(Df[a] * Df[((a[0] + g[0]) % 2, (a[1] + g[1]) % 4, (a[2] + g[2]) % q)] for a in G)
            assert ac == lam, (g, ac)
        assert sum(val * val for val in Df.values()) == n + lam
        # centres of the 8 channels computed from D directly
        cs = {}
        for a in [(a1, a2) for a1 in range(2) for a2 in range(4)]:
            X = np.array([sum(tau(a, u) * Df[(u[0], u[1], x)] for u in U) for x in range(q)])
            Xr = np.round(X.real).astype(int) + 1j * np.round(X.imag).astype(int)
            c = centre(Xr); assert len(c) == 1, (a, c)
            cs[a] = c[0]
        assert cs[(0, 0)] == 0
        vals = set(cs.values())
        key = tuple(sorted(a for a in cs if cs[a] == 0))
        pattern[key] = pattern.get(key, 0) + 1
        if len(vals) == 1: continue
        # need h0 in U[2] = {(1,0),(0,2),(1,2)} with c=0 iff tau(h0)=1, and one other value
        okh = None
        for h0 in [(1, 0), (0, 2), (1, 2)]:
            if all((cs[a] == 0) == (abs(tau(a, h0) - 1) < 1e-9) for a in cs) and len(vals) == 2: okh = h0
        if okh is None: viol += 1; continue
        two += 1
        # P4 parity: contraction to G/<h0> has constant parity along V in every row
        Wbar = {}
        for (u1, u2) in U:
            v2 = ((u1 + okh[0]) % 2, (u2 + okh[1]) % 4)
            k = min((u1, u2), v2)
            Wbar[k] = [Df[(u1, u2, x)] + Df[(v2[0], v2[1], x)] for x in range(q)]
        for k, row in Wbar.items():
            if len({r % 2 for r in row}) != 1: print('P4 PARITY VIOLATION', lam, k, row); viol += 1
    print('  lam', lam, 'solutions', len(full), 'two-centre', two, 'violations', viol)
    print('  patterns (characters at centre 0):', {k if len(k) < 8 else 'all': c for k, c in pattern.items()})
for lam in map(int, sys.argv[1:]): run(lam)
