"""Step 1 checks (exact):
 (a) multiplicative orders of 2 mod 7 and mod 49; -1 not a power of 2; Phi_7, Phi_49 mod 2 split
     into exactly two irreducible factors (degree 3 resp. 21), swapped by x -> 1/x;
 (b) exhaustive: all X in Z[zeta_7] with X*conj(X) = 196 (resp. 4, 49, 98) -- expected 7*u*zeta^j only;
 (c) the same statement read off real sets: O66, O67 (C7^3, n = 196), O500, O501 (C7 x C49, n = 98).
"""
import itertools, sys, os
import numpy as np
import cyc

# ---------- (a)
def order(a, m):
    k, x = 1, a % m
    while x != 1:
        x = x * a % m
        k += 1
    return k

print("(a) ord_7(2) =", order(2, 7), " ord_49(2) =", order(2, 49),
      " powers of 2 mod 49 contain -1:", 48 in {pow(2, i, 49) for i in range(42)},
      " powers of 2 mod 7 contain -1:", 6 in {pow(2, i, 7) for i in range(6)})

# GF(2)[x] with ints as bit masks
def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r

def pmod(a, m):
    dm = m.bit_length()
    while a.bit_length() >= dm:
        a ^= m << (a.bit_length() - dm)
    return a

def pgcd(a, b):
    while b:
        a, b = b, pmod(a, b)
    return a

def frob_pow(f, k):
    """x^(2^k) mod f."""
    r = 2  # x
    for _ in range(k):
        r = pmod(pmul(r, r), f)
    return r

def irreducible(f):
    d = f.bit_length() - 1
    if frob_pow(f, d) != pmod(2, f):
        return False
    for q in {q for q in range(1, d) if d % q == 0}:
        if pgcd(frob_pow(f, q) ^ 2, f) != 1:
            return False
    return True

def poly(exps):
    return sum(1 << e for e in exps)

phi7 = poly(range(7))
phi49 = poly(range(0, 49, 7))
f3, g3 = poly([3, 1, 0]), poly([3, 2, 0])
f21, g21 = poly([21, 7, 0]), poly([21, 14, 0])
print("    Phi_7  = (x^3+x+1)(x^3+x^2+1) mod 2:", pmul(f3, g3) == phi7, irreducible(f3), irreducible(g3))
print("    Phi_49 = (x^21+x^7+1)(x^21+x^14+1) mod 2:", pmul(f21, g21) == phi49, irreducible(f21), irreducible(g21))
print("    the two factors are reciprocal to each other (complex conjugation swaps the primes):",
      int(bin(f21)[2:][::-1], 2) == g21)

# ---------- (b) X in Z[zeta_7], X conj(X) = n: normalise the coefficient vector c (length 7) to sum 0
# (possible iff 7 | s^2 - n ... s = sum c, s^2 = n + 7 mu); then sum c^2 = 6n/7 and autocorrelation -n/7.
def flat_vectors(n):
    """all c in Z^7 with X = sum c_k zeta^k, X conj(X) = n. Uses s = sum c mod 7 in 0..6."""
    sols = []
    for s in range(7):
        # A(0) + 6 mu = s^2, A(0) - mu = n  ->  mu = (s^2 - n)/7, A(0) = n + mu
        if (s * s - n) % 7:
            continue
        mu = (s * s - n) // 7
        a0 = n + mu
        if a0 < 0:
            continue
        b = int(a0 ** 0.5) + 1
        rng = range(-b, b + 1)
        for c in itertools.product(rng, repeat=4):
            q4 = sum(x * x for x in c)
            if q4 > a0:
                continue
            s4 = sum(c)
            for c4 in rng:
                q5 = q4 + c4 * c4
                if q5 > a0:
                    continue
                # c5 + c6 = s - s4 - c4, c5^2 + c6^2 = a0 - q5
                su, sq = s - s4 - c4, a0 - q5
                # c5, c6 roots of t^2 - su t + (su^2 - sq)/2
                if (su * su - sq) % 2:
                    continue
                disc = 2 * sq - su * su
                if disc < 0:
                    continue
                r = int(round(disc ** 0.5))
                if r * r != disc or (su + r) % 2:
                    continue
                for c5 in {(su + r) // 2, (su - r) // 2}:
                    v = np.array(c + (c4, c5, su - c5), dtype=np.int64)
                    if all(int(np.dot(v, np.roll(v, d))) == mu for d in range(1, 4)):
                        sols.append(v)
    return sols

def describe(n, scale, units):
    sols = flat_vectors(n)
    expected = []
    for name, u in units.items():
        for j in range(7):
            expected.append(scale * cyc.mul(u, cyc.mono(7, j)))
    hit = sum(any(cyc.equal(s, e) for e in expected) for s in sols)
    distinct = len({tuple((s - s.min()).tolist()) for s in sols})
    print(f"(b) n = {n}: {len(sols)} solutions, {distinct} distinct elements, "
          f"{hit} of them of the form {scale}*u*zeta^j; expected {len(expected)}")

describe(4, 1, cyc.UNITS196)
describe(2, 1, cyc.UNITS98)
describe(49, 7, {"+1": cyc.ONE, "-1": -cyc.ONE})
describe(98, 7, cyc.UNITS98)
describe(196, 7, cyc.UNITS196)
