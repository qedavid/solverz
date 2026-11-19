"""H98 control: build the (243,22,1,2) PDS in Z_3^5 from the ternary Golay two-weight code (independent of the engines),
check PDS and the SDS (243,242,161) D = G - 0 - 2N directly, and check it against the rational-class constraint matrix."""
import itertools, math
import numpy as np
import pdscore as P

def polymul(a, b, p=3):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % p
    return r

def polydivmod(a, b, p=3):
    a = a[:]; q = [0] * max(1, len(a) - len(b) + 1); inv = pow(b[-1], -1, p)
    while len(a) >= len(b) and any(a):
        c = a[-1] * inv % p; d = len(a) - len(b); q[d] = c
        for i, y in enumerate(b): a[i + d] = (a[i + d] - c * y) % p
        while a and a[-1] == 0: a.pop()
    return q, a

xn1 = [2] + [0] * 10 + [1]                       # x^11 - 1, coefficients low -> high
divs = []
for coeffs in itertools.product(range(3), repeat=5):
    g = list(coeffs) + [1]
    q, rem = polydivmod(xn1, g)
    if not rem: divs.append(g)
print('monic degree-5 divisors of x^11-1 over F3:', divs)
shape = [3] * 5
for g in divs:
    gen = polymul([2, 1], g)                     # (x - 1) g(x), degree 6 -> [11,5] cyclic code
    G = np.array([[0] * i + gen + [0] * (11 - len(gen) - i) for i in range(5)]) % 3
    wts = set()
    for u in itertools.product(range(3), repeat=5):
        w = (np.array(u) @ G) % 3; wts.add(int(np.count_nonzero(w)))
    cols = [tuple(int(c) for c in G[:, j]) for j in range(11)]
    N = sorted(set(cols) | {P.neg(c, shape) for c in cols})
    pds = P.pds_check(N, shape, 22, 1, 2)
    E = P.elements(shape); zero = (0,) * 5; Ns = set(N)
    D = {x: (0 if x == zero else (-1 if x in Ns else 1)) for x in E}
    sds = P.sds_check(D, shape, 242, 161)
    xc, yc, A = P.char_matrix(shape)
    xvec = np.array([1 if c[0] in Ns else 0 for c in xc]); A = np.array(A)
    vals = set((A @ xvec).tolist())
    # broken input: swap one class of N for one outside
    i_in = next(j for j, c in enumerate(xc) if c[0] in Ns); i_out = next(j for j, c in enumerate(xc) if c[0] not in Ns)
    xb = xvec.copy(); xb[i_in] = 0; xb[i_out] = 1
    Nb = [x for j, c in enumerate(xc) if xb[j] for x in c]
    print('g', g, 'weights', sorted(wts), '|N|', len(N), 'PDS(243,22,1,2)', pds, 'SDS(243,242,161)', sds,
          'char values', sorted(vals), '| broken: char ok', set((A @ xb).tolist()) <= {4, -5}, 'pds', P.pds_check(Nb, shape, 22, 1, 2))
