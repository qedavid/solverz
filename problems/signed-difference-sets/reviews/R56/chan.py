# Channels of a {0,+-1} function on an abelian group, exact arithmetic in Z[zeta_u], and the test of
# Tan 2018 Thm 3.4's conclusion X^(t) = +-zeta_u^e * g * X. Independent of exists_check.py.
import itertools, math
from functools import lru_cache

def prime_factors(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def part(a, primes):
    """Largest divisor of a built from the given primes."""
    r = 1
    for p in primes:
        while (a // r) % p == 0: r *= p
    return r

def generated(q, m):
    s, x = set(), 1 % m
    while x not in s:
        s.add(x); x = x * q % m
    return s

@lru_cache(None)
def cyclotomic(u):
    """Phi_u as a coefficient tuple, lowest degree first."""
    num = [-1] + [0] * (u - 1) + [1]
    for d in range(1, u):
        if u % d == 0:
            den = cyclotomic(d)
            q = [0] * (len(num) - len(den) + 1)
            num = list(num)
            for i in range(len(q) - 1, -1, -1):
                q[i] = num[i + len(den) - 1]
                for j, c in enumerate(den): num[i + j] -= q[i] * c
            assert not any(num)
            num = q
    return tuple(num)

def reduce(vec, u):
    """vec: length-u integer vector, sum vec[j] zeta_u^j. Returns the canonical form mod Phi_u."""
    phi = cyclotomic(u); deg = len(phi) - 1
    a = list(vec)
    for i in range(len(a) - 1, deg - 1, -1):
        c = a[i]
        if c:
            for j in range(deg + 1): a[i - deg + j] -= c * phi[j]
    return tuple(a[:deg])

def mul(a, b, u):
    r = [0] * u
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y: r[(i + j) % u] += x * y
    return r

class Split:
    """G = prod Z_a, split as U x V with U the Sylow subgroups for the primes of gcd(v, n)."""
    def __init__(self, inv, n):
        self.inv = list(inv); self.n = n
        self.v = math.prod(inv)
        self.P = [p for p in prime_factors(self.v) if n % p == 0]
        self.uinv = [part(a, self.P) for a in inv]
        self.vinv = [a // b for a, b in zip(inv, self.uinv)]
        self.U = math.prod(self.uinv); self.V = math.prod(self.vinv)
        self.expU = math.lcm(*self.uinv); self.expV = math.lcm(*self.vinv)
        self.velems = list(itertools.product(*[range(a) for a in self.vinv]))
    def characters(self):
        """Nontrivial characters of U as (c, u): chi(x) = zeta_u^(sum c_i x_i (expU/a_i) / (expU/u))."""
        for c in itertools.product(*[range(a) for a in self.uinv]):
            if not any(c): continue
            ex = [ci * (self.expU // a) for ci, a in zip(c, self.uinv)]
            g = math.gcd(self.expU, *ex)
            yield c, self.expU // g, [e // g for e in ex]
    def channel(self, D, ex, u):
        """D: dict element -> +-1. Returns dict V-element -> length-u raw vector."""
        X = {}
        for x, s in D.items():
            xu = [xi % a for xi, a in zip(x, self.uinv)]
            xv = tuple(xi % a for xi, a in zip(x, self.vinv))
            j = sum(e * a for e, a in zip(ex, xu)) % u
            X.setdefault(xv, [0] * u)[j] += s
        return X
    def admissible(self, u):
        """Every t mod m = lcm(u, expV), prime to m, with sigma_t fixing every prime ideal above n in Q(zeta_m):
        t mod (q-free part of m) in <q> for every prime q | n."""
        m = math.lcm(u, self.expV)
        T = [t for t in range(1, m + 1) if math.gcd(t, m) == 1]
        for q in prime_factors(self.n):
            mq = m
            while mq % q == 0: mq //= q
            if mq > 1:
                S = generated(q, mq)
                T = [t for t in T if t % mq in S]
        return m, T

def weight_check(sp, X, u):
    """XX^(-1) = n exactly, in Z[zeta_u][V]."""
    acc = {}
    conj = lambda a: [a[(-j) % u] for j in range(u)]
    for g, a in X.items():
        for h, b in X.items():
            d = tuple((gi - hi) % m for gi, hi, m in zip(g, h, sp.vinv))
            p = mul(a, conj(b), u)
            r = acc.setdefault(d, [0] * u)
            for j in range(u): r[j] += p[j]
    zero = tuple([0] * len(sp.vinv))
    for d, r in acc.items():
        c = reduce(r, u)
        want = reduce([sp.n if (d == zero and j == 0) else 0 for j in range(u)], u)
        if c != want: return False
    return zero in acc

def multiplier_holds(sp, X, u, t):
    """Is X^(t) = eps * zeta_u^e * g * X for some eps, e, g? Returns (eps, e, g) or None."""
    Xr = {g: reduce(a, u) for g, a in X.items()}
    Xr = {g: a for g, a in Xr.items() if any(a)}
    Xt = {}
    for g, a in X.items():
        b = [0] * u
        for j, c in enumerate(a): b[j * t % u] += c
        b = reduce(b, u)
        if any(b): Xt[tuple(gi * t % m for gi, m in zip(g, sp.vinv))] = b
    if len(Xt) != len(Xr): return None
    h0 = next(iter(Xt))
    for g0 in Xr:  # h0 = g + g0
        g = tuple((a - b) % m for a, b, m in zip(h0, g0, sp.vinv))
        for eps in (1, -1):
            for e in range(u):
                ok = True
                for h, a in Xr.items():
                    sh = [0] * u
                    raw = list(a) + [0] * (u - len(a))
                    for j, c in enumerate(raw): sh[(j + e) % u] += eps * c
                    hh = tuple((x + y) % m for x, y, m in zip(h, g, sp.vinv))
                    if Xt.get(hh) != reduce(sh, u): ok = False; break
                if ok: return eps, e, g
    return None
