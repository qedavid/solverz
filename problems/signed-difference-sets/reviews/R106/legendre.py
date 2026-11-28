"""F1: the Legendre sequence on Z_p is an almost binary nearly perfect sequence of type -1 (X X* = p - G)."""
import sys

def legendre(x, p):
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1

def primes(lo, hi):
    return [q for q in range(lo, hi) if all(q % r for r in range(2, int(q ** 0.5) + 1))]

bad = []
for p in primes(3, 32):
    a = [legendre(x, p) for x in range(p)]
    corr = [sum(a[(x + d) % p] * a[x] for x in range(p)) for d in range(p)]
    ok = corr[0] == p - 1 and all(c == -1 for c in corr[1:]) and a.count(0) == 1
    ok = ok and p * p > 2 * p and max(abs(t) for t in a) ** 2 < p / 2
    print(p, "type -1 NPS, energy per slice <= 1 < p/2:", ok)
    if not ok:
        bad.append(p)
sys.exit(1 if bad else 0)
