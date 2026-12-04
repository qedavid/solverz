"""R143: the examples and the unnumbered claims of Sections 5 and 6, recomputed (own code)."""
import cmath
import math

from sweep import F_schmidt, chain_Fs, in_M, order, phi, powers_mod, primes_of


def isqrt_exact(x):
    r = math.isqrt(x)
    return r if r * r == x else None


print("Example 5.8  (77,45,1): n =", 45 - 1, "= 4*11; s =", isqrt_exact(44 + 77), "; p = 11, w = 7: 3 <= w <= p - 2:",
      3 <= 7 <= 11 - 2, "; 11 || 44:", 44 % 11 == 0 and 44 % 121 != 0)

n, v, k, lam = 39, 69, 64, 25
print("Example 5.11 (69,64,25): n =", k - lam, "; s =", isqrt_exact(n + lam * v), "; gcd(v, n) =", math.gcd(v, n))
print("   4 mod 3 =", 4 % 3, "; 3^3 mod 23 =", 3 ** 3 % 23, "; 13^5 mod 69 =", 13 ** 5 % 69,
      "; 4 in M(13, 69):", in_M(4, 13, 69), "; gcd(39, 23) =", math.gcd(39, 23), "; gcd(42, 23) =", math.gcd(42, 23))
orb = sorted({tuple(sorted({y * 4 ** j % 23 for j in range(22)})) for y in range(23)})
print("   orbits of y -> 4y on Z_23 have sizes", [len(o) for o in orb], "; squares:",
      sorted({y * y % 23 for y in range(1, 23)}) == list(orb[1]) or sorted({y * y % 23 for y in range(1, 23)}) == list(orb[2]))
weights = sorted({a + b + c for a in (0, 1) for b in (0, 11) for c in (0, 11)})
ok = [kap for kap in weights if any((23 * kap - z * z) % 3 == 0 for z in range(3))]
print("   weights", weights, "-> after 23 kappa = z^2 (mod 3):", ok)
sums = sorted({a + b + c for a in ok for b in ok for c in ok}, reverse=True)
print("   sums of three, largest first:", sums[:4], "; 64 among them:", 64 in sums)
# all t of Theorem 5.10 for this case
ts = [t for t in range(1, 69) if math.gcd(t, 69) == 1 and t % 3 == 1 and t % 23 in powers_mod(3, 23) and in_M(t, 13, 69)]
print("   all t of (5.4) modulo 69:", ts)

print("Example 6.5  (200,139,18): n =", 139 - 18, "; s =", isqrt_exact(121 + 18 * 200),
      "; 11^j = 1 + 10j (mod 100):", all(pow(11, j, 100) == (1 + 10 * j) % 100 for j in range(10)),
      "; phi(100) n =", phi(100) * 121, "; u F c^2 =", 100 * 10 * 4)
print("   F(100,121) =", F_schmidt(100, 121), "; Result 6.1 gives n <=", 4 * 20 * 20 // phi(20),
      "; chain F's of Corollary 6.3 for u = 100, n = 121:", sorted(chain_Fs(100, 121)),
      "; with 4 | d:", sorted(chain_Fs(100, 121, four=True)))
print("   F = 5 in Theorem 6.4: every 1 + 5j prime to 100:", all(math.gcd(1 + 5 * j, 100) == 1 for j in range(20)))
for F in (20, 10):
    print("   F =", F, ": phi(u) n <= u F c^2:", phi(100) * 121 <= 100 * F * 4)

print("Example 6.8  (55,13,2): n =", 13 - 2, "; s =", isqrt_exact(11 + 2 * 55), "; Corollary 5.7 also applies (p = 11, w = 5):",
      3 <= 5 <= 11 - 2)

# the sentence after Corollary 6.3
i = 1j
X = 1 + i
print("u = 4: sigma_3(1 + i) / (1 + i) =", (1 - i) / X, "= zeta_4^3 =", i ** 3,
      "; root of unity times 1 + i:", [r * X for r in (1, i, -1, -i)])
print("   chain F's for u = 4, n = 2:", sorted(chain_Fs(4, 2)), "; with 4 | d:", sorted(chain_Fs(4, 2, four=True)))

# Section 5.2, first lines: p || n and p | v give p^2 not | v (all parameter sets with v <= 300)
cnt = 0
for v in range(2, 301):
    for lam in range(-v, v + 1):
        for s in range(0, v + 1):
            n = s * s - lam * v
            k = n + lam
            if n <= 0 or k < 0 or k > v or (k - s) % 2:
                continue
            for p in primes_of(n):
                if n % (p * p) and v % (p * p) == 0:
                    cnt += 1
print("parameter sets with v <= 300, p || n and p^2 | v:", cnt)

# proof of Theorem 6.7: the identities (6.3) and sum R^2 for random integer f (no hypothesis on f needed for (6.3))
import random
random.seed(1)
for p, e in ((3, 5), (5, 3), (7, 3), (5, 7)):
    u = p * e
    f = [random.randint(-3, 3) for _ in range(u)]
    z = cmath.exp(2j * cmath.pi / u)
    chi = [sum(f[x] * z ** (zz * x) for x in range(u)) for zz in range(u)]
    a = [sum(f[x] for x in range(u) if x % e == h) for h in range(e)]
    b = [sum(f[x] for x in range(u) if x % p == h) for h in range(p)]
    s = sum(f)
    err = 0
    for x in range(u):
        U = sum(chi[zz] * z ** (-zz * x) for zz in range(u) if math.gcd(zz, u) == 1)
        err = max(err, abs(u * f[x] - (U + e * a[x % e] + p * b[x % p] - s)))
    print(f"(6.3) for a random f on Z_{u}: max error {err:.2e}")
