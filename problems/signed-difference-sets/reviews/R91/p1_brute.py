"""Independent check of P1 by brute force: every 0/1 vector a on U (enough, since M contains 2Z[U]) with all tau(a) in 2Z[zeta];
pattern tau -> tau(a)/2 mod pi (= sum of the integer coordinates of tau(a)/2 in the power basis, mod 2). Is it affine in
tau mod Uhat^2 (i.e. in the restriction of tau to U[2])?"""
import itertools, sys
import numpy as np
def run(U):
    E = list(itertools.product(*[range(n) for n in U])); N = len(E); e = max(U)
    # character a: tau(u) = zeta_e^(sum a_i u_i e/n_i). Represent value in Z[x]/(x^(e/2)+1) (e >= 2): exponent j -> +x^j or -x^(j-e/2)
    h = e // 2
    M = np.zeros((N, N, h), dtype=np.int64)   # M[tau, u] = coefficient vector of tau(u)
    for ti, a in enumerate(E):
        for ui, u in enumerate(E):
            j = sum(ai * x * (e // n) for ai, x, n in zip(a, u, U)) % e
            if j < h: M[ti, ui, j] = 1
            else: M[ti, ui, j - h] = -1
    # a in Z[zeta_o] with o | e is embedded in Z[zeta_e]; 2 | (value in Z[zeta_e]) iff all coords even (power basis of Z[zeta_e]).
    # Valid because Z[zeta_o] is a direct summand spanned by a subset of the power basis of Z[zeta_e].
    key = np.array([[ai % 2 for ai, n in zip(a, U)] for a in E])
    aff = np.hstack([np.ones((N, 1), dtype=np.int64), key])
    # affine test: pattern p (0/1 over tau) is affine iff p is in GF(2) column span of aff
    def in_span(p):
        A = np.hstack([aff, p[:, None]]) % 2
        return rank2(A) == rank2(aff % 2)
    def rank2(A):
        A = A.copy() % 2; r = 0
        for c in range(A.shape[1]):
            piv = [i for i in range(r, A.shape[0]) if A[i, c]]
            if not piv: continue
            A[[r, piv[0]]] = A[[piv[0], r]]
            for i in range(A.shape[0]):
                if i != r and A[i, c]: A[i] ^= A[r]
            r += 1
        return r
    nmem = 0; bad = 0; pats = set()
    for bits in range(1 << N):
        a = np.array([(bits >> i) & 1 for i in range(N)], dtype=np.int64)
        val = np.einsum('tuj,u->tj', M, a)
        if np.any(val % 2): continue
        nmem += 1
        p = (val // 2).sum(axis=1) % 2
        pats.add(tuple(p))
    nonaff = [p for p in pats if not in_span(np.array(p))]
    print('U', U, 'members', nmem, 'distinct patterns', len(pats), 'non-affine', len(nonaff), flush=True)
for U in [tuple(map(int, s.split(','))) for s in sys.argv[1:]]:
    run(U)
