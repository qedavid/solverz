"""Section 9: recompute the printed sets and the constructions that are stated as 'not formalized'."""
import itertools
from sds import *
import numpy as np

def autocorr_cyclic(D, v):
    a = np.zeros(v); 
    for (x,), c in D.items(): a[x] = c
    f = np.fft.fft(a); ac = np.rint(np.fft.ifft(f * np.conj(f)).real).astype(np.int64)
    return ac
def sds_cyc(D, v):
    if any(c not in (-1, 0, 1) for c in D.values()): return None
    ac = autocorr_cyclic(D, v); lam = set(ac[1:].tolist())
    return (v, int(ac[0]), lam.pop()) if len(lam) == 1 else None

# Example 9.x doubling: (54,38,2)
K = (3, 3, 3)
def el(s): return tuple(int(c) for c in s)
Z = {el(s): 1 for s in '000 120 121 210 212 220 221 222'.split()}; Z.update({el(s): -1 for s in '122 211'.split()})
T = {el(s): 1 for s in '001 002 010 012 100 110'.split()}; T.update({el(s): -1 for s in '011 020 201'.split()})
print('doubling example: Z', sds_params(Z, K), 'T', sds_params(T, K), 'disjoint', not (set(Z) & set(T)))
D = {}
for y in elements(K):
    a, b = Z.get(y, 0) + T.get(y, 0), Z.get(y, 0) - T.get(y, 0)
    if a: D[(0,) + y] = a
    if b: D[(1,) + y] = b
print('  doubled D', sds_params(D, (2, 3, 3, 3)))
# compare with Figure 1's Z and T (read from the PDF glyphs by fig1_halving.py's logic)
import importlib.util, io, contextlib
spec = importlib.util.spec_from_file_location('fig', __file__.replace('sec9_constructions.py', 'fig1_halving.py'))
fig = importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()): spec.loader.exec_module(fig)
print('  Example Z == Figure 1 Z:', fig.Z == Z, '  Example T == Figure 1 T:', fig.T == T)

# Prop 8.5 remark: lambda with 196 + 343 lambda a square, 0 <= k = 196 + lambda <= 343
print('Z7xZ49 lambdas:', [l for l in range(-1, 148) if 196 + 343 * l >= 0 and round((196 + 343 * l) ** .5) ** 2 == 196 + 343 * l])

# Finite fields GF(p^d) via a primitive polynomial
def gf(p, d):
    for coeffs in itertools.product(range(p), repeat=d):
        if coeffs[0] == 0: continue
        # poly x^d + c_{d-1} x^{d-1} + ... + c_0 ; coeffs = (c_0..c_{d-1})
        def mulx(v):
            top = v[-1]; w = [0] + list(v[:-1])
            return tuple((w[i] - top * coeffs[i]) % p for i in range(d))
        one = tuple([1] + [0] * (d - 1)); x = one; pw = []
        seen = set()
        for i in range(p ** d - 1):
            if x in seen: break
            seen.add(x); pw.append(x); x = mulx(x)
        if len(pw) == p ** d - 1 and x == one:
            return pw
    raise ValueError
def bose_rds(Qp, Qe):
    """Bose's RDS {x in GF(Q^2)^*: Tr(x)=1} as a set of logs in Z_{Q^2-1}, Q = Qp^Qe."""
    Q = Qp ** Qe; pw = gf(Qp, 2 * Qe); M = Q * Q - 1
    one = pw[0]
    R = [i for i in range(M) if tuple((a + b) % Qp for a, b in zip(pw[i], pw[(i * Q) % M])) == one]
    return Q, M, R
for n, (Qp, Qe) in [(2, (3, 2)), (3, (2, 4)), (4, (5, 2)), (6, (7, 2))]:
    Q, M, R = bose_rds(Qp, Qe)
    assert Q == (n + 1) ** 2, (n, Q)
    v = (Q + 1) * n
    img = sorted({r % v for r in R})
    assert len(img) == Q
    Nsub = {(Q + 1) * i % v for i in range(n)}
    res = None
    for g in range(v):
        Rt = {(r + g) % v for r in img}
        if not (Rt & Nsub):
            Dd = {(x,): 1 for x in Rt}; Dd.update({(x,): -1 for x in Nsub})
            res = sds_cyc(Dd, v); break
    print('R - N from Bose, n =', n, ': v =', v, 'params', res, ' expected', (n * ((n + 1) ** 2 + 1), (n + 1) ** 2 + n, n))
# Theorem 9.x(b) example: Bose Q = 9 in Z80, n = 8, G - 2R - N
Q, M, R = bose_rds(3, 2)
v = 80; Nsub = {10 * i for i in range(8)}
for g in range(v):
    Rt = {(r + g) % v for r in R}
    if not (Rt & Nsub): break
Dd = {(x,): 1 for x in range(v)}
for x in Rt: Dd[(x,)] -= 2
for x in Nsub: Dd[(x,)] -= 1
Dd = {x: c for x, c in Dd.items() if c}
print('G - 2R - N in Z80:', sds_cyc(Dd, 80))
# Singer construction, q = 7, 13, 19 (prime q = 1 mod 3)
for q in (7, 13, 19):
    pw = gf(q, 3); M = q ** 3 - 1; vS = q * q + q + 1
    S = sorted({i % vS for i in range(M) if pw[i][2] == 0})  # a 2-dim subspace: last coordinate 0
    Sd = {(x,): 1 for x in S}
    assert sds_cyc(Sd, vS) == (vS, q + 1, 1), sds_cyc(Sd, vS)
    N = vS // 3
    Y = {}
    for x in S: Y[x % N] = Y.get(x % N, 0) + 1
    GY = {(x,): 1 - Y.get(x, 0) for x in range(N) if 1 - Y.get(x, 0)}
    print('Singer q =', q, ': G - Y params', sds_cyc(GY, N), ' expected', (N, (q - 1) ** 2 // 3 + 1, (q - 1) * (q - 4) // 3))
