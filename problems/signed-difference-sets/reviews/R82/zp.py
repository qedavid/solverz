"""Refuter's independent tools: exact arithmetic in Z[zeta_p][Z_r] and the T-orbit channel enumerator."""
import itertools, math
def canon(a):            # Z[zeta_p] element as p-vector modulo the all-ones vector; canonical: last coord 0
    c = a[-1]; return tuple(x - c for x in a)
def shift(a, j, p):      # a * zeta^j
    return tuple(a[(i - j) % p] for i in range(p))
def conj(a, p):
    return tuple(a[(-i) % p] for i in range(p))
def mul(a, b, p):
    c = [0] * p
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y: c[(i + j) % p] += x * y
    return c
def tr_norm(a, p):       # Tr |a|^2 = p sum a^2 - (sum a)^2
    return p * sum(x * x for x in a) - sum(a) ** 2
def powers(a, m):
    s = set(); x = 1 % m
    while x not in s: s.add(x); x = x * a % m
    return s
def ordmod(a, m):
    return len(powers(a % m, m))
def tgroup(p, r, primes):
    """T = <p> mod r intersected, for each q, with <q^ord_p(q)> mod r."""
    T = powers(p % r, r)
    for q in primes:
        T &= powers(pow(q, ordmod(q, p), r), r)
    return T
def selfconj(p, r):
    return r <= 2 or (r - 1) in powers(p % r, r)
def is_scalar(Y, r, p, n):
    """Y: dict x -> p-vector. Is Y Y* = n in Z[zeta_p][Z_r]?"""
    acc = {}
    items = [(x, a) for x, a in Y.items() if any(a)]
    for x, a in items:
        for y, b in items:
            g = (x - y) % r
            c = mul(a, conj(b, p), p)
            s = acc.setdefault(g, [0] * p)
            for i in range(p): s[i] += c[i]
    for g in range(r):
        s = acc.get(g, [0] * p)
        target = [n if (g == 0 and i == 0) else 0 for i in range(p)]
        d = [s[i] - target[i] for i in range(p)]
        if len(set(d)) != 1: return False
    return True
def alphabet(p, box):
    out = {}
    for y in itertools.product(range(-box, box + 1) if box > 1 else (-1, 0, 1), repeat=p):
        c = canon(y)
        if any(c): out[c] = tr_norm(y, p)
    return out
def orbits(u0, r):
    seen = set(); out = []
    for x in range(r):
        if x in seen: continue
        o = [x]; y = x * u0 % r
        while y != x: o.append(y); y = y * u0 % r
        seen |= set(o); out.append(o)
    return out
def channels(p, r, n, T, box, cap=10**7):
    """All Y in Z[zeta_p][Z_r] with Y Y* = n, entries in the box, Y(u0 x) = eta Y(x) for some unit eta = +-zeta^j
    (centre 0).  box = 1: entries sum y_j zeta^j, y in {-1,0,1}^p; box = p: |l_j| <= p.  Returns (list, leaves, capped)."""
    A = alphabet(p, box)
    if len(T) == 1: return None
    u0 = next(u for u in T if len(powers(u, r)) == len(T))
    orbs = orbits(u0, r); budget = (p - 1) * n
    byN = sorted(set(A.values()))
    found = []; leaves = [0]
    units = [(s, j) for s in (1, -1) for j in range(p)]
    for s, j in units:
        def eta(a): return canon(tuple(s * x for x in shift(a, j, p)))
        # admissible value lists per orbit
        opts = []
        for o in orbs:
            L = []
            for a, N in A.items():
                if len(o) * N > budget: continue
                vals = [a]
                for _ in range(len(o) - 1): vals.append(eta(vals[-1]))
                if eta(vals[-1]) != a: continue
                L.append((len(o) * N, vals))
            opts.append(L)
        Y = {}
        def rec(i, rem):
            if leaves[0] > cap: return
            if rem == 0:
                leaves[0] += 1
                tot = [0] * p
                for a in Y.values():
                    for t in range(p): tot[t] += a[t]
                z = mul(tot, conj(tuple(tot), p), p)
                if len(set(z[t] - (n if t == 0 else 0) for t in range(p))) != 1: return
                if is_scalar(Y, r, p, n): found.append(((s, j), dict(Y)))
                return
            if i == len(orbs): return
            rec(i + 1, rem)
            for w, vals in opts[i]:
                if w > rem: continue
                for x, v in zip(orbs[i], vals): Y[x] = v
                rec(i + 1, rem - w)
                for x in orbs[i]: del Y[x]
        rec(0, budget)
    return found, leaves[0], leaves[0] > cap
