"""All solutions of the four family equations with q < 10^LIM, both signs of u kept (orbits of every seed with
w <= 2000 and both signs, forward under the unit; any solution reduces to such a seed). Primes by Miller-Rabin
(deterministic < 3e24, else 30 random bases: probable)."""
import math, sys, random
from octic import is_prime as isp_small
LIM = int(sys.argv[1]) if len(sys.argv) > 1 else 30
def isp(n):
    if n < 3 * 10**24: return isp_small(n)
    if n % 2 == 0: return False
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    rng = random.Random(n)
    for _ in range(30):
        x = pow(rng.randrange(2, n - 1), d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
FAM = {"L1": (8, 1, (3, 1), 9, lambda u: True), "L2": (8, 49, (3, 1), 441, lambda u: True),
       "S1": (18, 7, (17, 4), 25, lambda u: (4 * u - 2) % 9 == 0 or (-4 * u - 2) % 9 == 0),
       "S2": (18, 343, (17, 4), 1225, lambda u: (4 * u + 14) % 9 == 0 or (-4 * u + 14) % 9 == 0)}
bound = 10 ** LIM
for name, (D, N, (ux, uy), c, bok) in FAM.items():
    sols = set()
    for w in range(0, 2001):
        v = N + D * w * w; r = math.isqrt(v)
        if r * r != v: continue
        for a0 in (r, -r):
            a, b = a0, w
            while c + 64 * b * b < bound * 4:
                sols.add((abs(a), abs(b)))
                a, b = a * ux + D * b * uy, a * uy + b * ux
    qs = sorted({c + 64 * w * w for u, w in sols if w > 0 and bok(u) and c + 64 * w * w < bound})
    pr = [q for q in qs if isp(q)]
    print(name, f"q<1e{LIM}: candidates {len(qs)}, primes {len(pr)}:", pr if LIM <= 40 else [len(str(q)) for q in pr])
