"""R134: exact relative class number h^- of the CM subfield K of Q(zeta_p) fixed by a subgroup S of (Z/p)*, by the
analytic formula h^- = Q w prod_{chi odd} (-B_{1,chi}/2) (Q = 1 for prime conductor), the product taken exactly as a
resultant (negacyclic determinant, Bareiss). Validated on Q(sqrt(-p)) and on full Q(zeta_p).
usage: python hminus.py"""
import math
from fractions import Fraction
from r134nt import factor, order

def primitive_root(p):
    qs = list(factor(p - 1))
    for r in range(2, p):
        if all(pow(r, (p - 1) // q, p) != 1 for q in qs): return r

def det_bareiss(M):
    M = [row[:] for row in M]; n = len(M); sign = 1; prev = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            for i in range(k + 1, n):
                if M[i][k] != 0: M[k], M[i] = M[i], M[k]; sign = -sign; break
            else: return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[n - 1][n - 1]

def hminus(p, index, w_K=2):
    """K = fixed field of the subgroup of index `index` in (Z/p)* (cyclic); requires K CM (-1 not in the subgroup)"""
    g = index; r = primitive_root(p)
    assert g % 2 == 0 and ((p - 1) // 2) % g != 0          # -1 = r^((p-1)/2) not in <r^g>
    ind = [0] * p; x = 1
    for e in range(p - 1): ind[x] = e % g; x = x * r % p
    s = [0] * g
    for a in range(1, p): s[ind[a]] += a
    # odd characters: chi_j(r) = zeta_g^j with chi_j(-1) = -1  <=>  j * (p-1)/2 = g/2 (mod g)  <=>  j odd (as (p-1)/2 = g/2 mod g)
    assert ((p - 1) // 2) % g == g // 2
    half = g // 2
    c = [s[i] - s[i + half] for i in range(half)]          # P mod x^half + 1
    M = [[0] * half for _ in range(half)]                   # multiplication by P on basis 1, x, ..., x^(half-1)
    for col in range(half):
        for i in range(half):
            k = i + col
            if k < half: M[k][col] += c[i]
            else: M[k - half][col] -= c[i]
    res = det_bareiss(M)                                    # = prod over odd chi of sum_a chi(a) a
    h = Fraction(w_K) * Fraction(-1, 2 * p) ** half * res
    assert h.denominator == 1 and h > 0, h
    return int(h)

for p, h in [(7, 1), (23, 3), (47, 5), (2143, 13)]:
    assert hminus(p, 2) == h
for p, h in [(23, 3), (29, 8), (31, 9), (37, 37), (41, 121), (43, 211), (47, 695), (59, 41241), (61, 76301)]:
    assert hminus(p, p - 1, w_K=2 * p) == h, p
print('validated: h(-p) for p = 7, 23, 47, 2143; h^-(Q(zeta_p)) for p = 23..61 (Washington, table)')
for p in (151, 2143, 2089):
    g = (p - 1) // order(2, p)
    print(f'p={p}: index of <2> = {g}')
    for d in sorted(d for d in range(2, g + 1, 2) if g % d == 0 and ((p - 1) // 2) % d != 0):
        h = hminus(p, d)
        print(f'   CM subfield of degree {d}: h^- = {h} = {factor(h)}')
