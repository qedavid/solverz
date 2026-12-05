"""Independent enumeration of the four Pell families below 10^LIMIT and BPSW (own code) on every member.
Method: all solutions of u^2 - D w^2 = N are +-alpha*eps^k, +-conj(alpha)*eps^k (k in Z) for the finitely many
alpha with |w| <= Nagell bound; we take every (u, w) with |w| <= 50 (both signs) and iterate eps and eps^-1.
Then q from w, and the second form checked by solving for b directly (no use of pell.py's u-sign logic).
Cross-check: brute force over w <= BRUTE."""
import math, sys
LIMIT = 300
BRUTE = 3 * 10**6
FAM = {"L1": (8, 1, (3, 1), 9), "L2": (8, 49, (3, 1), 441), "S1": (18, 7, (17, 4), 25), "S2": (18, 343, (17, 4), 1225)}

def issq(n): return n >= 0 and math.isqrt(n) ** 2 == n

def sols(D, N, unit, wmax):
    ux, uy = unit
    out = set()
    for w0 in range(-50, 51):
        v = N + D * w0 * w0
        if not issq(v): continue
        for u0 in {math.isqrt(v), -math.isqrt(v)}:
            for direction in (1, -1):
                a, b = u0, w0
                for _ in range(2000):
                    if abs(b) > wmax and abs(a) > 10 * wmax * 10: break
                    assert a * a - D * b * b == N
                    if 0 < abs(b) <= wmax: out.add(abs(b))
                    if direction == 1: a, b = a * ux + D * b * uy, a * uy + b * ux
                    else: a, b = a * ux - D * b * uy, -a * uy + b * ux
    return out

def second(fam, w, q):
    """q in the second form, by solving directly for t or b"""
    if fam == "L1": return issq((q - 1) // 8) and (q - 1) % 8 == 0
    if fam == "L2": return (q - 49) % 8 == 0 and issq((q - 49) // 8)
    lin, c = (8, 1) if fam == "S1" else (-56, 49)
    disc = lin * lin - 72 * (c - q)                       # 18 b^2 + lin b + c - q = 0
    if not issq(disc): return False
    r = math.isqrt(disc)
    return any((-lin + s * r) % 36 == 0 for s in (1, -1))

# ---- BPSW: strong base-2 + strong Lucas (Selfridge method A)
def sprp2(n):
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    x = pow(2, d, n)
    if x in (1, n - 1): return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1: return True
    return False

def jacobi(a, n):
    a %= n; r = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5): r = -r
        a, n = n, a
        if a % 4 == 3 and n % 4 == 3: r = -r
        a %= n
    return r if n == 1 else 0

def strong_lucas(n):
    D = 5
    while True:
        j = jacobi(D, n)
        if j == -1: break
        if j == 0 and abs(D) != n: return False
        D = -D - 2 if D > 0 else -D + 2
    P, Q = 1, (1 - D) // 4
    d, s = n + 1, 0
    while d % 2 == 0: d //= 2; s += 1
    # compute U_d, V_d by binary method
    U, V, Qk = 1, P, Q % n
    inv2 = (n + 1) // 2
    for bit in bin(d)[3:]:
        U, V = U * V % n, (V * V - 2 * Qk) % n
        Qk = Qk * Qk % n
        if bit == "1":
            U, V = (P * U + V) * inv2 % n, (D * U + P * V) * inv2 % n
            Qk = Qk * Q % n
    if U == 0 or V == 0: return True
    for _ in range(s - 1):
        V = (V * V - 2 * Qk) % n
        Qk = Qk * Qk % n
        if V == 0: return True
    return False

SMALL = [p for p in range(2, 2000) if all(p % d for d in range(2, int(p**.5) + 1))]
def bpsw(n):
    if n < 2: return False
    for p in SMALL:
        if n % p == 0: return n == p
    if issq(n): return False
    return sprp2(n) and strong_lucas(n)

if __name__ == "__main__":
    # self test BPSW against trial division
    import random
    for n in range(2, 200000):
        isp = n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1))
        assert bpsw(n) == isp, n
    for n in [3215031751, 2152302898747, 3474749660383, 341550071728321, 3825123056546413051, 318665857834031151167461, 3317044064679887385961981]:
        assert not bpsw(n), n   # strong pseudoprimes to many bases: composite
    print("BPSW self-test ok")
    for fam, (D, N, unit, c) in FAM.items():
        wmax = math.isqrt((10**LIMIT - c) // 64) + 1
        S = sorted(w for w in sols(D, N, unit, wmax) if c + 64 * w * w < 10**LIMIT)
        br = [w for w in range(1, BRUTE + 1) if issq(N + D * w * w)]
        assert br == [w for w in S if w <= BRUTE], fam
        bad = [w for w in S if not second(fam, w, c + 64 * w * w)]
        pr = [(w, c + 64 * w * w) for w in S if bpsw(c + 64 * w * w)]
        print(fam, "solutions", len(S), "brute<=%d" % BRUTE, len(br), "second form fails", len(bad), "BPSW primes", len(pr))
        for w, q in pr:
            print("  ", len(str(q)), "digits", "w", "odd" if w % 2 else "even", q if q < 10**45 else str(q)[:20] + "...")
    sys.stdout.flush()
