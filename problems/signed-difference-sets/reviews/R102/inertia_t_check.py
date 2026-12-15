# Item 1e: are false_of_inertia's t-hypotheses satisfiable for all odd primes p != e (CRT)?
def primes(a, b): return [q for q in range(a, b) if all(q % r for r in range(2, int(q ** 0.5) + 1))]
def prim_root(p): return next(g for g in range(2, p) if len({pow(g, i, p) for i in range(1, p)}) == p - 1)
bad = []
for p in primes(3, 60):
    for e in primes(3, 60):
        if p == e: continue
        m = p * e; g = prim_root(p)
        t = next(x for x in range(1, m) if x % p == g and x % e == 1)
        w = pow(t - 1, -1, p)
        ok = (t % e == 1 and pow(t, p - 1, m) == 1 and (t - 1) * w % p == 1
              and len({pow(t, i, p) for i in range(p)} - {0}) == p - 1)
        if not ok: bad.append((p, e))
print("pairs checked:", len(primes(3, 60)) ** 2 - len(primes(3, 60)), "failing:", bad)
