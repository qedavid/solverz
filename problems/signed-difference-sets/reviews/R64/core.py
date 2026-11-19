"""H94 refuter: independent row structure and fibre rules (B pigeonhole, M1, Z2) in exact integer arithmetic.
Written from the statements only; does not import the F3 code."""
import math, itertools, csv, re, functools
import numpy as np

WT = r'problems/signed-difference-sets'

def factorize(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0: out[p] = out.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out

def selfconj(p, e):
    """-1 in <p> mod the p-free part e1 of e (e1 <= 2: true); -1 in <p> iff ord even and p^(ord/2) = -1."""
    while e % p == 0: e //= p
    if e <= 2: return True
    o = 1; x = p % e
    while x != 1: x = x * p % e; o += 1
    return o % 2 == 0 and pow(p, o // 2, e) == e - 1

def parse_key(key):
    mt = re.match(r'SDS\((-?\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)', key)
    v, k, lam = int(mt[1]), int(mt[2]), int(mt[3])
    return v, k, lam, [int(x) for x in mt[4].split(',')]

def load_instances():
    with open(WT + '/instances.csv', encoding='utf-8') as f:
        return {r['id']: r for r in csv.DictReader(f)}

class Row:
    def __init__(self, v, k, lam, fac):
        assert math.prod(fac) == v
        self.v, self.k, self.lam, self.fac = v, k, lam, list(fac)
        self.n = k - lam
        self.m = math.isqrt(self.n) if self.n >= 0 else -1
        self.H = False
        if self.m < 1 or self.m * self.m != self.n: return
        s2 = self.n + lam * v
        if s2 < 0: return
        self.s = math.isqrt(s2)
        if self.s * self.s != s2: return
        self.pm = sorted(factorize(self.m))
        self.pu = [p for p in self.pm if v % p == 0]
        self.expG = math.lcm(*fac)
        self.rigid = all(selfconj(p, self.expG) for p in self.pm)
        self.Uq, self.Vq = [], []
        for a in fac:
            for p, e in factorize(a).items():
                (self.Uq if p in self.pu else self.Vq).append(p ** e)
        self.oU = math.prod(self.Uq); self.oV = math.prod(self.Vq)
        self.H = self.rigid and self.oU > 1 and self.oV > 1
        self.taus = [((self.s - d * self.m) // self.oV, d) for d in (1, -1) if (self.s - d * self.m) % self.oV == 0]

    def fibre_sums(self, tau, d):
        return [tau + d * self.m] + [tau] * (self.oV - 1)

# ---------- M1 (with the m >= 3 fix) ----------
def M1_kill(r):
    if not r.H: return None
    if not r.taus: return 'T'
    reasons = []
    for tau, d in r.taus:
        why = None
        for sg in (1, -1):                       # X = 1 - D (sg=1) or 1 + D (sg=-1)
            mu = r.v - 2 * sg * r.s + r.lam
            for t in set(r.fibre_sums(tau, d)):
                w = r.oU - sg * t
                if w == r.m and r.m >= 3 and mu < r.m: why = 'mass %d = m on %s, mu = %d' % (w, '1-D' if sg == 1 else '1+D', mu)
        if why is None: return None
        reasons.append(why)
    return '; '.join(reasons)

# ---------- B pigeonhole ----------
def min_rank(exps, order_exp):
    es = sorted(exps, reverse=True)
    if sum(es) < order_exp: return None
    acc = 0
    for r, e in enumerate(es, 1):
        acc += e
        if acc >= order_exp: return r

def B_pigeon_kill(r):
    if not r.H: return None
    if not r.taus: return 'T'
    reasons = []
    for tau, d in r.taus:
        why = None
        for p in r.pu:
            a = factorize(r.m)[p]; pa = p ** a
            exps = []
            for q in r.Uq:
                if q % p == 0:
                    e = 0
                    while q % p == 0: q //= p; e += 1
                    exps.append(e)
            rk = min_rank(exps, a + 1)
            ts = r.fibre_sums(tau, d)
            if any(t % pa for t in ts): why = 'p=%d: fibre sum not divisible by p^a' % p; break
            if rk is None: continue
            need = sum(1 for t in ts if (t // pa) % p)
            pts = (p ** rk - 1) // (p - 1)
            if need > pts: why = 'p=%d: %d fibres need a point of an Omega_1 with %d points (rank %d)' % (p, need, pts, rk); break
        if why is None: return None
        reasons.append(why)
    return '; '.join(reasons)

# ---------- Z2 tables, exact per character order ----------
def phi_pp_mask(d):
    p = min(factorize(d)); q = d // p
    return sum(1 << (i * q) for i in range(p))

def red_table(d):
    P = phi_pp_mask(d); deg = P.bit_length() - 1
    out = []; x = 1
    for u in range(d):
        out.append(x)
        x <<= 1
        if x >> deg & 1: x ^= P
    return out

@functools.lru_cache(None)
def achievable(Uq, z, cap=3000000):
    """N0 values over z-subsets Z of U = prod Z_q (one odd prime) with every chi != 1: Zhat(chi) = 0 or a root of unity
    mod 2 in Z[zeta_(ord chi)]; None if more than cap subsets. Translation: WLOG 0 in Z."""
    Uq = tuple(Uq); oU = math.prod(Uq)
    if z == 0 or z == oU: return frozenset([oU - 1])
    if z > oU - z: return achievable(Uq, oU - z, cap)
    if math.comb(oU - 1, z - 1) > cap or math.lcm(*Uq) > 62: return None   # bitmask residues need exp U < 63
    els = list(itertools.product(*[range(q) for q in Uq]))
    groups = {}
    for c in els[1:]:
        d = math.lcm(*[q // math.gcd(q, x) for q, x in zip(Uq, c)])
        groups.setdefault(d, []).append(c)
    data = []
    for d, cs in groups.items():
        E = math.lcm(*Uq)  # level in Z_E, a multiple of E/d; exponent of zeta_d = level/(E/d)
        M = np.array([[(sum(ci * xi * (E // q) for ci, xi, q in zip(c, x, Uq)) % E) // (E // d) for x in els] for c in cs], dtype=np.int64)
        R = np.array(red_table(d), dtype=np.int64)
        data.append((M, R, np.array(sorted(set(red_table(d))), dtype=np.int64)))
    out = set()
    combos = itertools.combinations(range(1, oU), z - 1)
    first = True
    while True:
        chunk = list(itertools.islice(combos, 20000))
        if not chunk and not first: break
        first = False
        if z > 1 and not chunk: break
        Bx = np.array(chunk, dtype=np.int64).reshape(len(chunk), z - 1) if z > 1 else np.zeros((1, 0), dtype=np.int64)
        okall = np.ones(Bx.shape[0], dtype=bool); n0 = np.zeros(Bx.shape[0], dtype=np.int64)
        for M, R, roots in data:
            rem = np.repeat(R[M[:, 0]][:, None], Bx.shape[0], axis=1)
            for j in range(Bx.shape[1]): rem ^= R[M[:, Bx[:, j]]]
            zero = rem == 0
            okall &= (zero | np.isin(rem, roots)).all(axis=0)
            n0 += zero.sum(axis=0)
        out |= set(int(x) for x in np.unique(n0[okall]))
        if z == 1: break
    return frozenset(out)

def Z2_allowed(r, t, cap=3000000):
    Uq = tuple(sorted(r.Uq)); oU = r.oU; m = r.m
    out = []
    for kc in range(abs(t), oU + 1):
        if (kc - t) % 2: continue
        num = oU * kc - t * t
        if num % (m * m): continue
        S = num // (m * m)
        if S > oU - 1: continue
        A = achievable(Uq, oU - kc, cap)
        if A is not None and (oU - 1 - S) not in A: continue
        out.append(kc)
    return out

def Z2_kill(r, cap=3000000):
    if not r.H or len(r.pu) != 1 or r.pu[0] == 2 or r.m % 2 == 0: return None
    if not r.taus: return 'T'
    reasons = []
    for tau, d in r.taus:
        sp = Z2_allowed(r, tau + d * r.m, cap); pl = Z2_allowed(r, tau, cap)
        sums = set(sp)
        for _ in range(r.oV - 1): sums = {x + y for x in sums for y in pl if x + y <= r.k}
        if r.k in sums: return None
        reasons.append('tau=%d,d=%d: special %s plain %s' % (tau, d, sp, pl))
    return '; '.join(reasons)
