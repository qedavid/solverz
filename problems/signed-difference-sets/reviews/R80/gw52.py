"""Non-degenerate test objects: all CW(52, 36) on Z4 x Z13 (p = 3, f = 3, t = 27 = 3 mod 4) produced by the Z4 join with
|W| <= 1 (each is a genuine weighing object: all channel norms are 36). On each: H1-H3 (halved Z^1 on Z2 x Z13 integral,
flat, p-fixed about a centre), H4 (Ys at Y0's centre), FM1 (R = D^(t) D^(-1) / 9 on U x {0}), and the centres of all
channels (are they distinct anywhere?)."""
import numpy as np, itertools
from z4check import orbit_list
q, p, m = 13, 3, 3
L1 = orbit_list(q, p, 3, 9, 0, 2)
T1 = np.array(sorted({tuple(sg * np.roll(Y, h)) for Y in L1 for h in range(q) for sg in (1, -1)}))
def centres(Y):  # c with Y(p(y-c)+c) = Y(y)
    return [c for c in range(q) if all(Y[(p * (y - c) + c) % q] == Y[y] for y in range(q))]
objs = set()
for Y0 in L1:  # lambda = 0: L0 = L1 elements (sum 3), centred
    for Ys in T1:
        if np.any((Y0 - Ys) % 2): continue
        a = (Y0 - Ys) // 2; b = (Y0 + Ys) // 2
        if np.abs(a).max() > 1: continue
        for T in T1:
            if np.abs(b + T).max() <= 1 and np.abs(b - T).max() <= 1:
                W = np.array([b + T, a, b - T, a]); objs.add(W.tobytes())
print('objects', len(objs))
bad = dict(gw=0, h1=0, h3=0, h4=0, fm1=0); distinct = 0; prod = 0
for ob in objs:
    W = np.frombuffer(ob, dtype=np.int64).reshape(4, q)
    if not np.allclose(np.abs(np.fft.fft2(W)) ** 2, 36): bad['gw'] += 1; continue
    if np.any((W[:2] - W[2:]) % 2): bad['h1'] += 1
    Z = (W[:2] + W[2:]) // 2
    ok = any(all(Z[(p * (i - ci)) % 2 + ci - 2 * ((p * (i - ci) % 2 + ci) // 2), (p * (x - cx) + cx) % q] == Z[i, x]
                 for i in range(2) for x in range(q)) for ci in range(2) for cx in range(q))
    if not ok: bad['h3'] += 1
    Y0 = W.sum(0) // 2; Ys = (W[0] - W[1] + W[2] - W[3]) // 2; Yt = (W[0] - W[2]) // 2; Yt2 = (W[1] - W[3]) // 2
    c0, cs = centres(Y0), centres(Ys)
    if set(c0) != set(cs): bad['h4'] += 1
    ct = centres(Yt) if np.any(Yt) else centres(Yt2)
    if set(ct) != set(c0): distinct += 1
    if np.linalg.matrix_rank(W.astype(float)) == 1: prod += 1
    Dt = W[[(-i) % 4 for i in range(4)]]  # t = 27 = -1 on Z4, = 1 on Z13
    C = np.rint(np.real(np.fft.ifft2(np.fft.fft2(Dt) * np.conj(np.fft.fft2(W))))).astype(int)
    if np.any(C % 9) or np.any((C // 9)[:, 1:]): bad['fm1'] += 1
print('failures', bad, '; objects whose order-4 channel has a different centre from Y0:', distinct, '; rank-1 (product) objects:', prod)
