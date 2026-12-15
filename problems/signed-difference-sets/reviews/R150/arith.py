"""R150: arithmetic checks for R149 U1 and U2(i).

U1: for u = p^2 w (p odd prime, p not dividing w) and gcd(n, w) = 1, compare
  (A) a t with t = 1 (mod p w), t != 1 (mod u), t in the decomposition group of every prime of n mod u
      (Result 2.2 of Leung-Schmidt: t = r^e modulo the r-free part of u, as Lean's `hdec`),
  (B) p^2 does not divide F(p^2 w, n), F from Leung-Schmidt Def. 2.6, coded literally,
  (C) every prime q != p of n has q^(p-1) != 1 (mod p^2) and p not dividing ord_w(q).
U2(i): for u = p w and gcd(n, w) = 1, compare
  (A') a t with t = 1 (mod w), t a primitive root mod p, in the decomposition groups mod u,
  (B') L-S Thm B (ii) ord_p(q) = p - 1 and (iii) gcd(ord_w(q), p - 1) = 1 for primes q != p of n,
  and (i) p^2 not dividing F(p w, n).
"""
from math import gcd


def factorint(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def primerange(a, b):
    return [x for x in range(max(a, 2), b) if all(x % d for d in range(2, int(x ** 0.5) + 1))]


def n_order(q, m):
    q %= m
    x, k = q, 1
    while x != 1:
        x = x * q % m
        k += 1
    return k


def primes_of(n):
    return sorted(factorint(n)) if n > 1 else []


def vp(n, p):
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def ord_mod(q, m):
    return 1 if m == 1 else n_order(q, m)


def F(m, n):
    """Leung-Schmidt Def. 2.6, literally: least b_i >= 1 per prime p_i of m."""
    fm = factorint(m)
    qs = primes_of(n)
    out = 1
    for pi, ci in fm.items():
        bi = None
        for b in range(1, ci + 1):
            ok = True
            for q in qs:
                if m % 2 == 1 or q == 2:
                    mq = 1
                    for pj in fm:
                        if pj != q:
                            mq *= pj
                else:
                    mq = 4
                    for pj in fm:
                        if pj not in (2, q):
                            mq *= pj
                a = (q == pi and (pi, b) != (2, 1))
                bb = (b == ci)
                c = (q != pi and pow(q, ord_mod(q, mq), pi ** (b + 1)) != 1)
                if not (a or bb or c):
                    ok = False
                    break
            if ok:
                bi = b
                break
        out *= pi ** bi
    return out


def in_dec(t, r, u):
    """t in the decomposition group of r modulo u: t = r^e mod (r-free part of u)."""
    up = u // r ** vp(u, r)
    if up == 1:
        return True
    x, seen = 1, set()
    while x not in seen:
        if (t - x) % up == 0:
            return True
        seen.add(x)
        x = x * r % up
    return False


def u1(p, w, n):
    u = p * p * w
    qs = primes_of(n)
    A = any(t % (p * w) == 1 % (p * w) and t % u != 1 % u and all(in_dec(t, q, u) for q in qs)
            for t in range(u) if gcd(t, u) == 1)
    B = F(u, n) % (p * p) != 0
    C = all(pow(q, p - 1, p * p) != 1 and ord_mod(q, w) % p != 0 for q in qs if q != p)
    return A, B, C


def u2(p, w, n):
    u = p * w
    qs = primes_of(n)
    A = any(t % w == 1 % w and n_order(t % p, p) == p - 1 and all(in_dec(t, q, u) for q in qs)
            for t in range(u) if gcd(t, u) == 1)
    Bi = F(u, n) % (p * p) != 0
    B = all(ord_mod(q, p) == p - 1 and gcd(ord_mod(q, w), p - 1) == 1 for q in qs if q != p)
    return A, Bi, B


if __name__ == "__main__":
    # sanity: L-S Example 2.7, F(165^2, 165) = 3 * 5^2 * 11^2
    assert F(165 ** 2, 165) == 3 * 25 * 121, F(165 ** 2, 165)
    # sanity: L-S Example 3.1, F(4 * 165^2, 165^2) = 4 * 165^2 / 3
    assert F(4 * 165 ** 2, 165 ** 2) == 4 * 165 ** 2 // 3
    print("L-S Examples 2.7 and 3.1 reproduced")
    n1 = bad1 = 0
    stats = {True: 0, False: 0}
    for p in primerange(3, 14):
        for w in range(1, 61):
            if w % p == 0:
                continue
            for n in range(1, 301):
                if gcd(n, w) != 1:
                    continue
                A, B, C = u1(p, w, n)
                n1 += 1
                stats[A] += 1
                if not (A == B == C):
                    bad1 += 1
                    if bad1 <= 10:
                        print("U1 mismatch", p, w, n, A, B, C)
    print(f"U1: {n1} triples (p<=13, w<=60, n<=300, gcd(n,w)=1); t exists in {stats[True]}, "
          f"not in {stats[False]}; mismatches A/B/C: {bad1}")
    n2 = bad2 = 0
    stats = {True: 0, False: 0}
    for p in primerange(3, 30):
        for w in range(1, 61):
            if w % p == 0:
                continue
            for n in range(1, 201):
                if gcd(n, w) != 1:
                    continue
                A, Bi, B = u2(p, w, n)
                n2 += 1
                stats[A] += 1
                if not Bi or A != B:
                    bad2 += 1
                    if bad2 <= 10:
                        print("U2 mismatch", p, w, n, A, Bi, B)
    print(f"U2(i): {n2} triples (p<=29, w<=60, n<=200, gcd(n,w)=1); t exists in {stats[True]}, "
          f"not in {stats[False]}; mismatches (A' vs (ii)+(iii), or (i) failing): {bad2}")
