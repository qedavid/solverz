"""R146: the examples and printed numbers of Appendix A.5 and A.6, recomputed."""
from itertools import product
from math import gcd
import numpy as np
from common import factor, isqrt_exact, autocorr

print("== Z_140, n = 121 (after Prop split search)")
pars = [(k, lam) for lam in range(-140, 141) for k in [121 + lam] if 0 < k <= 140 and isqrt_exact(k + lam * 139) is not None]
print("parameters (140,k,lambda) with n = 121:", pars)
print("11^f mod 140:", sorted({pow(11, f, 140) for f in range(1, 13)}), "; 71 = 11^3 mod 140:", pow(11, 3, 140) == 71)
print("71x = x+70 for odd x, 71x = x for even x:", all((71 * x - x) % 140 == (70 if x % 2 else 0) for x in range(140)))
print("11*70 = 70 mod 140:", 11 * 70 % 140 == 70, "; S = 4Z_140 has", len({4 * x % 140 for x in range(140)}), "elements, 70 in S:",
      70 in {4 * x % 140 for x in range(140)}, "; S u (S+70) = even elements:",
      {4 * x % 140 for x in range(140)} | {(4 * x + 70) % 140 for x in range(140)} == set(range(0, 140, 2)))
# W on S = Z_35 = Z_5 x Z_7, |W| <= 2, W(11 x) = W(x), W W^(-1) = 121. 11 = 1 mod 5, 11 = 4 mod 7 (orbits {0}, squares, non-squares).
cls = [0, 1, 1, 2, 1, 2, 2]
assert all(cls[4 * j % 7] == cls[j] for j in range(7))
trip = list(product(range(-2, 3), repeat=3))
# first the image B on Z_5 (B = A0 + 3 A1 + 3 A2, B B^(-1) = 121)
vals = sorted({a + 3 * b + 3 * c for a, b, c in trip})
Bs = []
for B in product(vals, repeat=5):
    if sum(x * x for x in B) != 121:
        continue
    if all(sum(B[i] * B[(i + g) % 5] for i in range(5)) == 0 for g in range(1, 5)):
        Bs.append(B)
print("images B on Z_5 with B B^(-1) = 121:", len(Bs), sorted(set(tuple(sorted(map(abs, B))) for B in Bs)))
found = 0
leaves = 0
for B in Bs:
    opts = [[t for t in trip if t[0] + 3 * t[1] + 3 * t[2] == B[i]] for i in range(5)]
    for ch in product(*opts):
        if sum(t[0] ** 2 + 3 * t[1] ** 2 + 3 * t[2] ** 2 for t in ch) != 121:
            continue
        leaves += 1
        W = np.array([[ch[i][cls[j]] for j in range(7)] for i in range(5)])
        R = autocorr(W)
        R[0, 0] -= 121
        if not R.any():
            found += 1
print("W on Z_35 with |W| <= 2, W^(11) = W, W W^(-1) = 121: leaves with square sum 121:", leaves, "solutions:", found)

print("\n== Thm coset counts on Z_3^2: all D_y in {0,+-1}^9 whose line sums are congruent mod 3 on each of the 4 lines")
lines = [(1, 0), (1, 1), (1, 2), (0, 1)]
tab = {}
for D in product((-1, 0, 1), repeat=9):
    A = np.array(D).reshape(3, 3)
    ok = True
    for a, b in lines:
        l = [0, 0, 0]
        for i in range(3):
            for j in range(3):
                l[(b * i - a * j) % 3] += A[i, j]
        if len({x % 3 for x in l}) != 1:
            ok = False
            break
    if ok:
        S, K = sum(D), sum(map(abs, D))
        assert S % 3 == 0
        tab.setdefault(S // 3, set()).add(K)
print({d: sorted(ks) for d, ks in sorted(tab.items())})
print("max support: Delta = 0:", max(tab[0]), "; |Delta| = 1:", max(tab[1]), "; |Delta| = 2:", max(tab[2]), "; |Delta| = 3:", max(tab[3]))

print("\n== Tomography mod 4, n = 169: X in Z[Z_3] with sum of squares 169 and sum +-13")
sol = sorted({tuple(sorted(X, key=lambda x: -abs(x))) for X in product(range(-13, 14), repeat=3)
              if sum(x * x for x in X) == 169 and abs(sum(X)) == 13})
print(sol, "residues mod 4:", sorted({tuple(sorted(x % 4 for x in X)) for X in sol}))

print("\n== Example (90,18,2), (90,72,8)")
for k, lam in [(18, 2), (72, 8)]:
    n = k - lam
    s = isqrt_exact(k + lam * 89)
    j = 0
    while n % 4 ** (j + 1) == 0:
        j += 1
    res = {r for r in range(2 ** j) if (9 * r - s) % 2 ** j == 0} | {r for r in range(2 ** j) if (9 * r + s) % 2 ** j == 0}
    print((90, k, lam), "n =", n, "s = +-", s, "4^j | n with j =", j, "residue of z mod 2^j:", res, "2k =", 2 * k)
# brute force for (90,18,2): d on Z_3^2 divisible by 4 with d d^(-1) = 16 is +-4[h0]; z = 2 mod 4, |z +- d| <= 10
print("d with 4 | d and sum d^2 = 16: one coefficient +-4. min of sum 2 max(|z|,|d|) = 8*4 + 8 =", 8 * 4 + 8, "> 36")
print("(90,72,8): |z(h0)| >= 4, |d(h0)| >= 8, sum 12 > 10")

print("\n== Thm period pair: the hypotheses on the cases of PeriodPairRows")
def norms_div4(b):
    N = int((4 * b / 3) ** 0.5) + 2
    return all(c % 4 == 0 and d % 4 == 0 for c in range(-N, N + 1) for d in range(-N, N + 1) if c * c - c * d + d * d == b)
for name, E, r, k, lam in [("N626", 9, 7, 38, 1), ("N634", 9, 7, 41, 4), ("N8400", 27, 7, 48, 11), ("N8466", 27, 7, 112, 3),
                           ("N8496", 27, 7, 144, 35), ("N8511", 27, 7, 145, 108), ("N8580", 27, 7, 169, 60),
                           ("N23729", 27, 11, 185, 4), ("N23768", 27, 11, 201, 44), ("N8568", 27, 7, 168, 17)]:
    p = k - lam
    v = E * r
    prime = factor(p) == {p: 1}
    sq = sorted({x * x % r for x in range(1, r)})
    pw = sorted({pow(p, f, r) for f in range(r)})
    adm = [b for b in range(0, 4 * p // r + 1) if isqrt_exact((4 * p - r * b) * b) is not None]
    c1 = all(norms_div4(b) for b in adm)
    c2 = all(4 * p - r * b > 16 * E for b in adm)
    print(name, "p =", p, "prime", prime, "p mod 3 =", p % 3, "p | v:", v % p == 0, "powers = squares:", pw == sq,
          "s^2:", isqrt_exact(k + lam * (v - 1)), "admissible b:", adm, "first condition:", c1, "second:", c2)

print("\n== Fibre residues: the identity sum (N a - s)^2 = N (N Q - s^2), symbolic check on random data")
rng = np.random.default_rng(1)
for _ in range(3):
    N = int(rng.integers(2, 9)); a = rng.integers(-5, 6, N); s = int(a.sum()); Q = int((a * a).sum())
    assert int(((N * a - s) ** 2).sum()) == N * (N * Q - s * s)
print("ok")
