"""SDS checker from the definition (as lean/SignedDifferenceSets/Statement.lean IsSDS):
D: G -> {-1,0,1}, #supp D = k, sum_x D(x) D(x+g) = lam for every g != 0; G = C_m1 x ... x C_mr.
Two independent integer methods: (a) np.roll over every shift (v <= 6000), (b) pair differences of the support."""
import site, sys; sys.path.append(site.getusersitepackages())  # run with -I; numpy is in user site
import numpy as np
from math import prod

def check_array(ms, k, lam, A):
    """A: integer array of shape ms with entries in {-1,0,1}. Returns 'ok' or a reason."""
    A = np.asarray(A, dtype=np.int64).reshape(ms)
    if not np.isin(A, [-1, 0, 1]).all(): return 'coefficient not in {-1,0,1}'
    if int((A != 0).sum()) != k: return 'support %d != k %d' % (int((A != 0).sum()), k)
    v = prod(ms)
    res = []
    if v <= 6000:
        bad = 0
        for idx in np.ndindex(*ms):
            s = int((A * np.roll(A, shift=[-i for i in idx], axis=tuple(range(len(ms))))).sum())  # sum_x A(x) A(x+g)
            want = k if not any(idx) else lam
            if s != want: bad += 1
        res.append('roll:%d bad' % bad)
    # pair method
    sup = np.argwhere(A != 0); sg = A[tuple(sup.T)]
    idx = np.zeros((len(sup), len(sup)), dtype=np.int64); mult = 1
    for i in reversed(range(len(ms))):
        idx += ((sup[None, :, i] - sup[:, None, i]) % ms[i]) * mult; mult *= ms[i]
    prodsg = (sg[:, None] * sg[None, :]).ravel()
    plus = np.bincount(idx.ravel()[prodsg > 0], minlength=v); minus = np.bincount(idx.ravel()[prodsg < 0], minlength=v)
    auto = plus - minus
    bad = int((auto[1:] != lam).sum()) + int(auto[0] != k)
    res.append('pair:%d bad' % bad)
    return 'ok' if all(r.endswith(':0 bad') for r in res) else ';'.join(res)

def check_vector(ms, k, lam, vec):
    """vec in lexicographic order, last coordinate fastest."""
    if len(vec) != prod(ms): return 'length %d != v' % len(vec)
    return check_array(ms, k, lam, np.array(vec).reshape(ms))

if __name__ == '__main__':
    # self-test: Paley SDS(5,4,-1,[5]) is {1,2,3,4} all +1? auto(g)=3 for ordinary (5,4,3); signed: quadratic residues +, nonresidues -
    qr = {1, 4}; vec = [0] + [1 if i in qr else -1 for i in range(1, 5)]
    print('Paley(5,4,-1)', check_vector([5], 4, -1, vec))
    print('broken', check_vector([5], 4, -1, [0, 1, 1, -1, 1]))
    print('wrong lam', check_vector([5], 4, 1, vec))
    # ordinary (7,3,1) {1,2,4}
    print('(7,3,1)', check_vector([7], 3, 1, [1 if i in (1, 2, 4) else 0 for i in range(7)]))
    print('(7,3,1) in wrong group order', check_vector([7], 3, 1, [1 if i in (1, 2, 4) else 0 for i in range(6)] ))
    # (16,6,2) in C4xC4: ordinary DS {(0,1),(0,2),(1,0),(2,0),(1,1)...} use (16,6,2) in Z2^4 bent: build via check
    import itertools
    # Z3xZ3 (9,8,-1) not tested; ordinary (16,6,2) in [2,2,2,2]: support of a bent function x1x2+x3x4 = 1
    A = np.zeros((2, 2, 2, 2), dtype=int)
    for x in itertools.product(range(2), repeat=4):
        if (x[0] * x[1] + x[2] * x[3]) % 2 == 1: A[x] = 1
    print('(16,6,2) bent', check_array([2, 2, 2, 2], 6, 2, A))
