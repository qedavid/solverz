"""R144: positive control for the third family of claim (1). E = {+-(x^i mod g) : 0 <= i < 11} in F3[x]/(g) = Z3^5,
g = x^5 + x^4 - x^3 + x^2 - 1 (a generator of the ternary Golay code, so E is the set of syndromes of the 22 weight-1
errors, the Berlekamp-van Lint-Seidel PDS). Checks: g | x^11 - 1; E is a (243, 22, 1, 2) PDS; D = G - [0] - 2E is an
SDS (243, 242, 161) with s = 198; E = E^(-1). Then flips one sign and checks the SDS test rejects it."""
import itertools

import numpy as np

P = 3
G_POLY = [-1, 0, 1, -1, 1, 1]  # coefficients of x^0..x^5


def polymod(a, g):
    a = [c % P for c in a]
    while len(a) >= len(g):
        c = a[-1]
        if c:
            sh = len(a) - len(g)
            for i, gi in enumerate(g):
                a[sh + i] = (a[sh + i] - c * gi) % P
        a.pop()
    return a + [0] * (len(g) - 1 - len(a))


def main():
    assert polymod([-1] + [0] * 10 + [1], G_POLY) == [0] * 5, "g does not divide x^11 - 1"
    cols = [tuple(polymod([0] * i + [1], G_POLY)) for i in range(11)]
    E = set(cols) | {tuple((-c) % P for c in col) for col in cols}
    assert len(E) == 22
    els = list(itertools.product(range(P), repeat=5))
    idx = {x: i for i, x in enumerate(els)}
    v = len(els)
    e = np.zeros(v, dtype=np.int64)
    for x in E:
        e[idx[x]] = 1
    add = np.array([[idx[tuple((a + b) % P for a, b in zip(x, g))] for g in els] for x in els])
    neg = np.array([idx[tuple((-a) % P for a in x)] for x in els])
    assert np.array_equal(e[neg], e)
    N = np.array([(e * e[add[:, j]]).sum() for j in range(v)])
    lam_in = {int(N[j]) for j in range(1, v) if e[j]}
    mu_out = {int(N[j]) for j in range(1, v) if not e[j]}
    print("E: |E| =", int(e.sum()), " lambda_E values", lam_in, " mu_E values", mu_out)
    D = np.ones(v, dtype=np.int64); D[0] = 0; D[e == 1] = -1
    corr = np.array([(D * D[add[:, j]]).sum() for j in range(v)])
    print("D: s =", int(D.sum()), " k =", int((D != 0).sum()), " off-peak values", set(corr[1:].tolist()))
    D2 = D.copy(); j = int(np.nonzero(D2 == 1)[0][0]); D2[j] = -1
    corr2 = np.array([(D2 * D2[add[:, g]]).sum() for g in range(v)])
    print("one sign flipped: off-peak values", sorted(set(corr2[1:].tolist())))


if __name__ == "__main__":
    main()
