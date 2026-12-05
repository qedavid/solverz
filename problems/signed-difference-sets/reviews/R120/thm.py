"""Independent implementation of Johnson's Theorem A, R1/R2 and the translate step, and a tester
that checks every intermediate claim for every unit t of a given signed difference set."""
import math, itertools
import numpy as np

def factor(n):
    f = {}; p = 2
    while p * p <= n:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def vq(n, q):
    c = 0
    while n and n % q == 0: n //= q; c += 1
    return c

def powers_mod(q, m):
    if m == 1: return {0}
    s = set(); x = 1 % m
    while x not in s: s.add(x); x = x * q % m
    return s

def good(q, t, e):
    eq = e // q ** vq(e, q)
    pw = powers_mod(q, eq)
    return (t % eq if eq > 1 else 0) in pw or ((-1) % eq if eq > 1 else 0) in pw

class SDS:
    def __init__(self, ms, D):  # D: numpy int array shape ms with entries -1,0,1
        self.ms = tuple(ms); D = np.asarray(D, dtype=np.int64).reshape(self.ms)
        if (D == 1).sum() < (D == -1).sum(): D = -D
        self.D = D; self.v = int(np.prod(ms)); self.e = math.lcm(*ms)
        self.P = int((D == 1).sum()); self.N = int((D == -1).sum()); self.k = self.P + self.N
        self.s = self.P - self.N
        ac = self.corr(D, D)
        flat = ac.ravel()
        self.lam = int(flat[1]) if self.v > 1 else 0
        self.ok = self.v > 1 and int(flat[0]) == self.k and all(int(x) == self.lam for x in flat[1:])
        self.n = self.k - self.lam
        self.beta = self.lam + min(self.k, self.v - self.s) - self.s
        self.idx = np.array(list(itertools.product(*(range(m) for m in self.ms))))
    def corr(self, A, B):
        """(A B^(-1))(x) = sum_b A(b + x) B(b)."""
        fa = np.fft.fftn(A); fb = np.fft.fftn(B)
        return np.rint(np.real(np.fft.ifftn(fa * np.conj(fb)))).astype(np.int64)
    def power(self, t):
        out = np.zeros(self.ms, dtype=np.int64)
        tgt = tuple(((t * self.idx[:, i]) % m) for i, m in enumerate(self.ms))
        out[tgt] = self.D.ravel()
        return out
    def F(self, t):
        Dt = self.power(t)
        return self.corr(Dt, self.D) - self.lam
    def Mt(self, t):
        M = 1
        for q, a in factor(self.n).items():
            if good(q, t, self.e): M *= q ** max(0, a - vq(self.v, q))
        return M
    def Bt(self, t):
        """R1/R2 modulus as stated in the docstring of ramified_multiplier_extension."""
        B = 1; e = self.e
        for p, a in factor(self.n).items():
            if not good(p, t, e): continue
            w = vq(self.v, p); c = max(0, a - w)
            if w and t % e != 1:
                ep = e // p ** vq(e, p)
                if (t - 1) % ep == 0:
                    j = vq(t - 1, p)
                    eps = 1 if (a % 2 == 0 and selfconj(p, ep)) else 0
                    c = max(c, min(a, a - w + j + eps))
                if vq(e, p) == w and (self.lam % p == 0 or (p > 2 and pow(t, (p ** w - 1) // 2, p) == 1)):
                    c = max(c, 1)
            B *= p ** c
        return B

def selfconj(p, m):
    if m <= 2: return math.gcd(p, m) == 1
    if math.gcd(p, m) != 1: return False
    return (m - 1) in powers_mod(p, m)

def units(e):
    return [t for t in range(1, e) if math.gcd(t, e) == 1] if e > 1 else [0]

def orbit_sizes(ms, H):
    """Sizes of the H-orbits on G (H a set of units mod e)."""
    e = math.lcm(*ms); seen = set(); sizes = []
    for x in itertools.product(*(range(m) for m in ms)):
        if x in seen: continue
        orb = {tuple(t * a % m for a, m in zip(x, ms)) for t in H}
        seen |= orb; sizes.append(len(orb))
    return sizes

def forced(m, e):
    common = None
    for q in factor(m):
        pw = powers_mod(q, e)
        common = pw if common is None else common & pw
    return common

def monomial_only_brute(sizes, m):
    """Brute force: no integer vector c on orbits with sum l c = m, sum l c^2 = m^2 other than +m on a size-1 orbit."""
    # enumerate with pruning by energy
    sizes = sorted(sizes, reverse=True)
    sols = []
    def rec(i, s, en, vals):
        if en > m * m: return
        if i == len(sizes):
            if s == m and en == m * m: sols.append(tuple(vals))
            return
        l = sizes[i]; top = math.isqrt((m * m - en) // l)
        for c in range(-top, top + 1):
            vals.append(c); rec(i + 1, s + l * c, en + l * c * c, vals); vals.pop()
            if len(sols) > 3: return
    rec(0, 0, 0, [])
    return all(sum(1 for c in sol if c) == 1 for sol in sols)

import functools
@functools.lru_cache(maxsize=None)
def rigid(m, ms):
    if m == 1: return True
    v = int(np.prod(ms))
    if math.gcd(m, v) != 1: return False
    e = math.lcm(*ms); H = forced(m, e)
    sizes = orbit_sizes(ms, H)
    if m <= 12:
        return monomial_only_brute(sizes, m)
    from collections import Counter
    c = Counter(sizes)
    return m >= 5 and c.get(1) == 1 and all(2 * x > m * m - m for x in c if x > 1)

def clauses(S, M):
    """Which of (a),(b),(c) fire for modulus M."""
    out = []
    if M > S.beta: out.append('a')
    if S.k == S.v and math.lcm(4, M) > S.beta: out.append('b')
    for d in divisors(M):
        if math.gcd(S.n // d, S.v) == 1 and rigid(S.n // d, tuple(S.ms)): out.append('c'); break
    return out

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]
