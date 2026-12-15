"""R142: Section 8's examples and the numbers in its proofs, recomputed."""
import itertools, math, cmath
import numpy as np
from common import load, is_sds, autocorr

print("== Lemma 8.1 on Z_p^r: N, alpha, N - alpha, by counting hyperplanes ==")
for p, r in [(2, 2), (2, 3), (3, 2), (3, 3), (5, 2), (7, 2), (2, 4)]:
    vecs = list(itertools.product(range(p), repeat=r))
    forms = []  # one linear form per hyperplane (normalised: first nonzero coordinate 1)
    for f in vecs:
        nz = [a for a in f if a]
        if nz and nz[0] == 1:
            forms.append(f)
    N = len(forms)
    alphas = {sum(1 for f in forms if sum(a * b for a, b in zip(f, z)) % p == 0) for z in vecs if any(z)}
    assert N == (p**r - 1) // (p - 1) and alphas == {(p**(r - 1) - 1) // (p - 1)}
    print(f"p={p} r={r}: N={N} alpha={alphas} N-alpha={N - alphas.pop()} (= p^(r-1) = {p**(r-1)})")

print("\n== (8.1) on random D in Z[G], G = Z_p^2 x Z_c ==")
rng = np.random.default_rng(1)
for p, c in [(3, 2), (5, 1), (7, 3)]:
    D = rng.integers(-1, 2, size=(p, p, c))
    a = D.sum(axis=2)
    s = int(D.sum())
    lines = [(1, m) for m in range(p)] + [(0, 1)]  # direction vectors of the p+1 lines
    ok = True
    for g in itertools.product(range(p), repeat=2):
        tot = 0
        for d in lines:
            tot += sum(int(a[(g[0] + j * d[0]) % p, (g[1] + j * d[1]) % p]) for j in range(p))
        ok &= tot == s + p * int(a[g])
    print(f"p={p} c={c}: sum_L Y_L(g+L) = s + p a(g) for all g: {ok}")

print("\n== Example 8.3: (147,134,85) in Z_7 x Z_21 ==")
v, k, lam = 147, 134, 85
n = k - lam
p, c = 7, 3
s2 = n + lam * v
s = math.isqrt(s2)
q = math.isqrt(1 + lam * c)
print("n", n, "s^2", s2, "s", s, s * s == s2, "1+lam c", 1 + lam * c, "q", q, q * q == 1 + lam * c, "s = pq", s == p * q)
print("cp", c * p, "< q+p-1 =", q + p - 1, c * p < q + p - 1, "; p | q+1:", (q + 1) % p == 0)
# all Y in [-cp, cp]^7 with Y Y^(-1) = p^2 + lam c p Z_7 and sum s: exhaustive (sum of squares bounds the search)
target_sq = p * p + lam * c * p
sols = []
def rec(pre, su, sq):
    i = len(pre)
    if i == p:
        if su == s and sq == target_sq:
            Y = pre
            if all(sum(Y[x] * Y[(x + g) % p] for x in range(p)) == lam * c * p for g in range(1, p)):
                sols.append(tuple(Y))
        return
    rem = p - i - 1
    for y in range(-c * p, c * p + 1):
        nsq = sq + y * y
        if nsq > target_sq:
            continue
        nsu = su + y
        if abs(s - nsu) > rem * c * p:
            continue
        # Cauchy-Schwarz on the rest
        if rem and (s - nsu) ** 2 > rem * (target_sq - nsq):
            continue
        rec(pre + [y], nsu, nsq)
rec([], 0, 0)
print("solutions of the conditions of the contraction lemma on Z_7 (values, sum, autocorrelation):", len(sols))
print("  as multisets:", sorted({tuple(sorted(Y)) for Y in sols}))
print("  sum |Y| =", sum(abs(y) for y in sols[0]), "<= k:", sum(abs(y) for y in sols[0]) <= k, "; k - sum|Y| even:", (k - sum(abs(y) for y in sols[0])) % 2 == 0)
# and with -D (s = -112) the negatives. Line tomography at g = 0: every choice of one solution per line
vals0 = sorted({Y[0] for Y in sols})
print("  possible Y_L(L) values:", vals0, " residues mod 7:", sorted({y % 7 for y in vals0}))
bad = [t for t in itertools.product(vals0, repeat=p + 1) if (sum(t) - s) % p == 0]
print("  choices of (Y_L(L))_L over the 8 lines with sum - s divisible by 7:", len(bad))

print("\n== Theorem 8.2, the step 'delta = +-1, e a point': all integer d on Z_p with sum 0, sum of squares p(p-1), all congruent mod p ==")
for p in [2, 3, 5, 7]:
    found = set()
    R = range(-(p * p), p * p + 1)
    def rec2(pre, su, sq):
        if len(pre) == p:
            if su == 0 and sq == p * (p - 1):
                found.add(tuple(sorted(pre)))
            return
        for y in R:
            if pre and (y - pre[0]) % p:
                continue
            if sq + y * y > p * (p - 1):
                continue
            rec2(pre + [y], su + y, sq + y * y)
    rec2([], 0, 0)
    print(f"p={p}: {sorted(found)}")

print("\n== Proposition 8.5: the algebra ==")
w7 = cmath.exp(2j * cmath.pi / 7)
beta = -(w7 + w7**2 + w7**4)
print("beta + conj =", round((beta + beta.conjugate()).real, 9), " beta*conj =", round((beta * beta.conjugate()).real, 9),
      " beta^2 - (beta - 2) =", abs(beta**2 - (beta - 2)) < 1e-9)
print("order of 2 mod 49:", next(e for e in range(1, 50) if pow(2, e, 49) == 1), "; phi(49)/order =", 42 // next(e for e in range(1, 50) if pow(2, e, 49) == 1))
def tr7(z):  # trace Q(omega)/Q of z, given as complex number built from omega: sum over the 6 conjugates
    return z
def T(u_coeffs, i):
    # u = sum_j u_coeffs[j] omega^j ; trace of u*omega^i = sum_j u_j * tr(omega^(i+j)), tr(omega^m) = 6 if 7|m else -1
    return sum(cj * (6 if (i + j) % 7 == 0 else -1) for j, cj in u_coeffs.items())
two = {0: 2}
b2 = {0: -2, 1: -1, 2: -1, 4: -1}   # beta^2 = beta - 2
bb2 = {0: -2, 6: -1, 5: -1, 3: -1}  # conj
for name, u in [("2", two), ("beta^2", b2), ("conj beta^2", bb2)]:
    t = [T(u, i) for i in range(7)]
    print(f"u = {name}: T =", t, " sum", sum(t), " sum sq", sum(x * x for x in t), " mod 7:", sorted({x % 7 for x in t}))
print("7*168 =", 7 * 168, "; 49w = 7 S + 1176 m -> S = 7(w - 24 m):", 1176 // 7, 168 // 7)
print("Step 5: sigma with sigma + T(i) in {0,+-7} for all i:")
for name, u in [("2", two), ("beta^2", b2), ("conj beta^2", bb2)]:
    for eps in (1, -1):
        t = [eps * T(u, i) for i in range(7)]
        print(f"   u = {name}, eps = {eps}: sigma in", [sg for sg in range(-7, 8) if all(sg + x in (0, 7, -7) for x in t)])
print("Step 4, eps equal: residues 2(eps+eps') = +-4 mod 7; |sigma| <= 7 with sigma = 4 mod 7:", [x for x in range(-7, 8) if x % 7 == 4],
      " = -4 mod 7:", [x for x in range(-7, 8) if x % 7 == 3])
print("parameters (343,k,lam) with n = 196 (lam >= 0, k <= 343, s^2 = 196 + 343 lam a square):",
      [(343, 196 + l, l) for l in range(0, 148) if math.isqrt(196 + 343 * l) ** 2 == 196 + 343 * l])

print("\n== Proposition 8.5: the inversion (8.4) checked numerically on the stored sets in Z_7 x Z_49 ==")
import csv
from common import all_objects
zeta = cmath.exp(2j * cmath.pi / 49)
for o in all_objects():
    dims, v, k, lam, D = load(o)
    if dims != (7, 49):
        continue
    assert is_sds(D, k, lam)
    sigma = np.zeros((7, 7), dtype=np.int64)
    for x in range(7):
        for y in range(49):
            sigma[x, y % 7] += D[x, y]
    chi = {}
    for a in range(7):
        for t in range(1, 49):
            if t % 7 == 0:
                continue
            chi[(a, t)] = sum(int(D[x, y]) * w7 ** (a * t * x) * zeta ** (t * y) for x in range(7) for y in range(49) if D[x, y])
    err = 0.0
    for x in range(7):
        for y in range(49):
            rhs = 49 * sigma[x, y % 7] + sum(val * w7 ** (-a * t * x) * zeta ** (-t * y) for (a, t), val in chi.items())
            err = max(err, abs(rhs - 343 * D[x, y]))
    print(f"{o} {dims} ({v},{k},{lam}) n={k-lam}: SDS ok; max |343 D - (49 sigma + sum_a Tr(...))| = {err:.2e}")

print("\n== the sets in Z_7^3 with n = 196 ==")
for o in all_objects():
    dims, v, k, lam, D = load(o)
    if dims == (7, 7, 7):
        print(o, (v, k, lam), "n =", k - lam, "SDS:", is_sds(D, k, lam), "s =", int(D.sum()))
