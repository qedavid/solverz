"""Re-check C91S (signed Rule Q) kills on cyclic groups in plain Python: CW(v, s) with a given subgroup order m.
Usage: python verify_c91s.py v s m [v s m ...]. Prints whether (A, B, T) is reachable."""
import sys
from math import gcd


def primes(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    return out + ([n] if n > 1 else [])


def check(v, k, lam, s, m):
    n = k - lam
    assert gcd(v, n) == 1 and v % m == 0
    gen = set(range(v))
    for q in primes(n):
        pw, x = set(), 1
        while x not in pw:
            pw.add(x)
            x = x * q % v
        gen &= pw
    M = [t for t in gen if gcd(t, v) == 1]
    orbit = {}
    for x in range(v):
        if x not in orbit:
            for t in M:
                orbit[t * x % v] = x
    step = v // m  # P = <v/m>
    coset = {x: x % step for x in range(v)}  # cosets of P = residues mod v/m
    seen, groups = set(), []
    for c0 in range(step):
        if c0 in seen:
            continue
        members = {coset[t * c0 % v] for t in M}
        seen |= members
        sizes = {}
        for j in range(m):
            o = orbit[(c0 + j * step) % v]
            sizes[o] = sizes.get(o, 0) + 1
        opts = {(0, 0)}
        for sz in sizes.values():
            opts = {(a + da, b + db) for a, b in opts for da, db in ((0, 0), (sz, 0), (0, sz))}
        groups.append((len(members), opts))
    A, B, T = (k + s) // 2, (k - s) // 2, n + m * lam
    states = {(0, 0, 0)}
    for mu, opts in groups:
        states = {(a + mu * x, b + mu * y, t + mu * (x - y) ** 2) for a, b, t in states for x, y in opts
                  if a + mu * x <= A and b + mu * y <= B and t + mu * (x - y) ** 2 <= T}
    return (A, B, T) in states, len(groups), len(M)


if __name__ == "__main__":
    a = list(map(int, sys.argv[1:]))
    for i in range(0, len(a), 3):
        v, s, m = a[i:i + 3]
        print(f"CW({v},{s}) m={m}: reachable, groups, |M| =", check(v, s * s, 0, s, m))
