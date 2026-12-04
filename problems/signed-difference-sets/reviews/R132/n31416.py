"""R132: independent check of N31416, SDS(341,21,1) in Z_341 (no Lean code reused).

1. Parameters: s^2 = k + lam (v - 1), beta, Johnson's M_t for every unit t (own factorization and power test).
2. Orbit exhaust under x -> t x (t = 5, as in Lean): every D constant on the orbits with |P| - |N| = s, |P| + |N| = k,
   checked directly for sum_x D(x) D(x+g) = lam (g != 0). Validated on known sets first.
3. E35's group <2, 5>: its orbit sizes on Z_341.
"""
from itertools import product
from math import gcd

def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def vq(n, q):
    c = 0
    while n and n % q == 0: n //= q; c += 1
    return c

def q_part_free(e, q):
    while e % q == 0: e //= q
    return e

def is_good(e, q, t, allow_f0=True):
    m = q_part_free(e, q)
    pw, seen, f = 1 % m, set(), 0
    while (pw, f == 0) not in seen:
        seen.add((pw, f == 0))
        if (f > 0 or allow_f0) and (pw == t % m or pw == (-1) % m): return True
        pw = pw * q % m; f += 1
        if f > 2 * m + 2: break
    return False

def M(v, e, n, t, allow_f0=True):
    r = 1
    for q, a in factor(n).items():
        if is_good(e, q, t, allow_f0): r *= q ** max(0, a - vq(v, q))
    return r

def beta(v, k, lam, s): return lam + min(k, v - abs(s)) - abs(s)

def is_sds(v, D, k, lam):
    if sum(1 for x in D if x) != k: return False
    return all(sum(D[x] * D[(x + g) % v] for x in range(v)) == lam for g in range(1, v))

def orbits(v, gens):
    seen, out = set(), []
    for x in range(v):
        if x in seen: continue
        orb, stack = {x}, [x]
        while stack:
            y = stack.pop()
            for t in gens:
                z = t * y % v
                if z not in orb: orb.add(z); stack.append(z)
        seen |= orb; out.append(sorted(orb))
    return out

def exhaust(v, k, lam, gens, s):
    """All D: Z_v -> {-1,0,1} constant on the orbits of <gens>, |P|+|N| = k, |P|-|N| = s, that are SDS."""
    P, N = (k + s) // 2, (k - s) // 2
    orbs = orbits(v, gens); found, cands = [], 0
    def rec(i, p, nn, D):
        nonlocal cands
        if p > P or nn > N: return
        if i == len(orbs):
            if p == P and nn == N:
                cands += 1
                if is_sds(v, D, k, lam): found.append(tuple(D))
            return
        for sgn in (0, 1, -1):
            for x in orbs[i]: D[x] = sgn
            rec(i + 1, p + (len(orbs[i]) if sgn == 1 else 0), nn + (len(orbs[i]) if sgn == -1 else 0), D)
        for x in orbs[i]: D[x] = 0
    rec(0, 0, 0, [0] * v)
    return cands, found

# --- validation: the checker and the exhaust on known sets, and a broken one
fano = [1 if x in (1, 2, 4) else 0 for x in range(7)]
cw74 = [-1 if x == 0 else (1 if x in (1, 2, 4) else 0) for x in range(7)]
sing13 = [1 if x in (0, 1, 3, 9) else 0 for x in range(13)]
print("validate is_sds fano (7,3,1):", is_sds(7, fano, 3, 1), " CW(7,4) (7,4,0):", is_sds(7, cw74, 4, 0),
      " Singer (13,4,1):", is_sds(13, sing13, 4, 1), " broken fano {1,2,5}:",
      is_sds(7, [1 if x in (1, 2, 5) else 0 for x in range(7)], 3, 1))
print("validate exhaust (7,3,1) t=2 s=3:", exhaust(7, 3, 1, [2], 3)[1][:3])
print("validate exhaust (13,4,1) t=3 s=4:", exhaust(13, 4, 1, [3], 4)[1][:3])
print("validate exhaust (7,4,0) t=2 s=2:", exhaust(7, 4, 0, [2], 2)[1][:3])

# --- N31416
v, k, lam, e = 341, 21, 1, 341
n = k - lam
ss = [s for s in range(-k, k + 1) if s * s == k + lam * (v - 1) and (k + s) % 2 == 0]
print("v k lam n:", v, k, lam, n, " factor v:", factor(v), " factor n:", factor(n), " admissible s:", ss)
for s in ss: print("  beta(s=%d) =" % s, beta(v, k, lam, s), " old bound v-2|s|+lam =", v - 2 * abs(s) + lam)
b = beta(v, k, lam, ss[0])
units = [t for t in range(2, v) if gcd(t, v) == 1]
firing = [t for t in units if M(v, e, n, t) > b]
firing_nof0 = [t for t in units if M(v, e, n, t, allow_f0=False) > b]
print("M_5 =", M(v, e, n, 5), " M_2 =", M(v, e, n, 2), " good primes for t=5:",
      [q for q in factor(n) if is_good(e, q, 5)])
print("units t != 1 with M_t > beta:", len(firing), firing, " same without q^0:", firing == firing_nof0)
print("W divisible by 5 needs 5 | n:", n % 5 == 0, " 5 > beta:", 5 > b)
o5 = orbits(v, [5])
print("orbits of x->5x:", len(o5), " sizes:", sorted(len(o) for o in o5))
for s in ss:
    c, f = exhaust(v, k, lam, [5], s)
    print("exhaust t=5 s=%d: candidates %d, SDS found %d" % (s, c, len(f)))
og = orbits(v, [2, 5])
print("E35 group <2,5>: orbit sizes", sorted(len(o) for o in og))
gen = {1}
for _ in range(400): gen |= {x * g % v for x in gen for g in (2, 5)}
print("|<2,5>| =", len(gen), " firing units generate it:", set(firing) | {1} <= gen)
for s in ss:
    c, f = exhaust(v, k, lam, [2, 5], s)
    print("exhaust <2,5> s=%d: candidates %d, SDS found %d" % (s, c, len(f)))
