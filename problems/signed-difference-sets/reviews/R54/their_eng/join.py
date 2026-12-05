# The join of channels and contraction (T1399; Tan 2018 Thm 3.4), for an SDS(v, k, lam) on G = U x V.
# U = Sylow subgroups for the primes of gcd(v, n); V = the rest, gcd(n, |V|) = 1.
#   contraction c on V: fixed by M (C10) for one translate of D in V;
#   channel X_chi in Z[zeta_u][V], one per Galois class of nontrivial characters chi of U: X X^(-1) = n and,
#   for every admissible t = 1 mod u, X^(t) = g_t X (validation.md, step 1).
# |U| D(x, h) = c(h) + sum over classes Tr(conj(chi(x)) X_chi(h)); the join searches the per-class lists for
# combinations whose sum is |U| times a {0, +-1} function. Lists by depth-first search in Python, join in kernel.rs.
import sys, math, itertools, time, os, subprocess, json, re
from functools import lru_cache
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
KERNEL = os.path.join(HERE, 'kernel3.exe')
ENUMK = os.path.join(HERE, 'enumk.exe')
ENGINE = 'rs'          # list search: 'rs' = enumk.exe (floating-point filter, then the exact check here), 'py' = the DFS below
_TAG = ['p%d' % os.getpid()]     # names this process's temporary kernel inputs (tmp/)
RAW_CAP = 300_000     # value sets from raw fibre patterns when there are at most this many
sys.setrecursionlimit(20000)

class Cut(Exception): pass

CAPS = dict(list_sec=20.0, list_nodes=3_000_000, value_cap=200_000, cand_cap=60_000, cand_cells=60_000_000,
            contr_cap=20_000, join_sec=20.0, join_mtries=100_000, max_sol=1, checks_per_step=24, done_cap=400)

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
    r = 1
    for p in primes:
        while (a // r) % p == 0: r *= p
    return r

def phi(u):
    r = u
    for p in prime_factors(u): r = r // p * (p - 1)
    return r

def mobius(m):
    r = 1
    for p in prime_factors(m):
        if m % (p * p) == 0: return 0
        r = -r
    return r

@lru_cache(None)
def ramanujan(u, m):
    """Tr_{Q(zeta_u)/Q}(zeta_u^m)."""
    g = math.gcd(u, m % u) if m % u else u
    return sum(mobius(u // d) * d for d in range(1, g + 1) if g % d == 0)

@lru_cache(None)
def cyclotomic(u):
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

@lru_cache(None)
def redmat(u):
    """(u, phi(u)) integer matrix: row j = zeta_u^j in the basis 1, zeta, ..., zeta^(phi(u)-1)."""
    ph = cyclotomic(u); d = len(ph) - 1
    rows = []
    for j in range(u):
        a = [0] * max(u, d + 1); a[j] = 1
        for i in range(len(a) - 1, d - 1, -1):
            c = a[i]
            if c:
                for t in range(d + 1): a[i - d + t] -= c * ph[t]
        rows.append(a[:d])
    return np.array(rows, dtype=np.int64)

def generated(q, m):
    s, x = set(), 1 % m
    while x not in s:
        s.add(x); x = x * q % m
    return s

def mult_order(q, m):
    if m == 1: return 1
    x, j = q % m, 1
    while x != 1: x = x * q % m; j += 1
    return j

def short_vectors(G, B, cap):
    """All integer vectors r with r^T G r <= B (Fincke-Pohst); G positive definite integer matrix."""
    d = len(G)
    q = [[float(G[i][j]) for j in range(d)] for i in range(d)]
    for i in range(d):
        for j in range(i + 1, d):
            q[j][i] = q[i][j]; q[i][j] = q[i][j] / q[i][i]
        for a in range(i + 1, d):
            for b in range(a, d): q[a][b] -= q[a][i] * q[i][b]
    out, x = [], [0] * d
    def rec(i, rem):
        if i < 0:
            out.append(tuple(x))
            if len(out) > cap: raise Cut('value set')
            return
        c = sum(q[i][j] * x[j] for j in range(i + 1, d))
        r = math.sqrt(max(rem, 0.0) / q[i][i])
        for xi in range(math.ceil(-c - r - 1e-9), math.floor(-c + r + 1e-9) + 1):
            x[i] = xi
            rec(i - 1, rem - q[i][i] * (xi + c) ** 2)
        x[i] = 0
    rec(d - 1, B + 1e-6)
    return out

class Row:
    def __init__(self, inv, k, lam):
        self.inv, self.k, self.lam = list(inv), k, lam
        self.n = n = k - lam; self.v = math.prod(inv)
        self.P = [p for p in prime_factors(self.v) if n % p == 0]
        self.ufull = [part(a, self.P) for a in inv]
        self.wfull = [a // b for a, b in zip(inv, self.ufull)]
        self.uinv = [u for u in self.ufull if u > 1]; self.vinv = [w for w in self.wfull if w > 1]
        self.nU, self.nV = math.prod(self.uinv), math.prod(self.vinv)
        self.expU = math.lcm(*self.uinv) if self.uinv else 1
        self.expV = math.lcm(*self.vinv) if self.vinv else 1
        self.uel = list(itertools.product(*[range(a) for a in self.uinv]))
        self.vel = list(itertools.product(*[range(a) for a in self.vinv]))
        self.uidx = {x: i for i, x in enumerate(self.uel)}
        self.vidx = {h: i for i, h in enumerate(self.vel)}
        self.vshape = tuple(self.vinv)
        vv = np.array(self.vel, dtype=np.int64).reshape(self.nV, len(self.vinv))
        mods = np.array(self.vinv, dtype=np.int64)
        strides = np.array([math.prod(self.vinv[i + 1:]) for i in range(len(self.vinv))], dtype=np.int64)
        self.vv, self.vmods, self.vstr = vv, mods, strides
        # addV[a][h] = index of h + a
        self.addV = (((vv[None, :, :] + vv[:, None, :]) % mods) * strides).sum(axis=2).astype(np.int32)
        uu = np.array(self.uel, dtype=np.int64).reshape(self.nU, len(self.uinv))
        umods = np.array(self.uinv, dtype=np.int64)
        ustr = np.array([math.prod(self.uinv[i + 1:]) for i in range(len(self.uinv))], dtype=np.int64)
        self.uu, self.umods, self.ustr = uu, umods, ustr
        self.addU = (((uu[None, :, :] + uu[:, None, :]) % umods) * ustr).sum(axis=2).astype(np.int32)
        # pairing of U with its dual (same coordinates): <c, x> = sum c_i x_i expU/u_i mod expU
        w = np.array([self.expU // a for a in self.uinv], dtype=np.int64)
        self.pair = ((uu[:, None, :] * uu[None, :, :] * w).sum(axis=2) % self.expU).astype(np.int64)
    def mulV(self, t):
        return ((self.vv * t % self.vmods) * self.vstr).sum(axis=1).astype(np.int32)
    def affV(self, t, g):
        return (((self.vv * t - np.array(g, dtype=np.int64)) % self.vmods) * self.vstr).sum(axis=1).astype(np.int32)
    def units(self):
        return [t for t in range(1, self.expV + 1) if math.gcd(t, self.expV) == 1]
    def admissible(self, u):
        """T_u: the t mod expV such that (1 mod u, t mod expV) fixes every prime above n in Q(zeta_lcm(u, expV))."""
        T = set(self.units())
        for q in prime_factors(self.n):
            uq = u
            while uq % q == 0: uq //= q
            step = mult_order(q, uq)
            T &= generated(pow(q, step, self.expV), self.expV)
        return sorted(T)
    def classes(self):
        """Galois classes of nontrivial characters of U: (rep index, order u, exponent array e(x), member indices)."""
        E, seen, out = self.expU, set(), []
        gal = [j for j in range(1, E + 1) if math.gcd(j, E) == 1]
        for ci, c in enumerate(self.uel):
            if ci == 0 or ci in seen: continue
            members = sorted({self.uidx[tuple(j * a % m for a, m in zip(c, self.uinv))] for j in gal})
            seen.update(members)
            col = self.pair[ci]                      # <c, x> for every x, in Z_expU
            g = math.gcd(E, *[int(a) for a in col])
            u = E // g
            out.append(dict(rep=ci, u=u, ex=(col // g).astype(np.int64), members=members))
        return out
    def to_G(self, D):
        """D: (nU, nV) array on U x V -> flat array over prod range(inv) (lexicographic, the all_*.txt order)."""
        out = np.zeros(self.v, dtype=np.int64)
        gstr = [math.prod(self.inv[i + 1:]) for i in range(len(self.inv))]
        upos = [i for i, u in enumerate(self.ufull) if u > 1]; vpos = [i for i, w in enumerate(self.wfull) if w > 1]
        for xi, x in enumerate(self.uel):
            for hi, h in enumerate(self.vel):
                xc = dict(zip(upos, x)); hc = dict(zip(vpos, h))
                idx = 0
                for i, a in enumerate(self.inv):
                    u, w = self.ufull[i], self.wfull[i]
                    r = next(g for g in range(a) if g % u == xc.get(i, 0) % u and g % w == hc.get(i, 0) % w)
                    idx += r * gstr[i]
                out[idx] = D[xi, hi]
        return out

def orbits_of_maps(nV, maps):
    """Orbits of the group generated by the permutations in maps (index arrays)."""
    seen = np.zeros(nV, dtype=bool); out = []
    for h in range(nV):
        if seen[h]: continue
        o, stack = [h], [h]; seen[h] = True
        while stack:
            y = stack.pop()
            for m in maps:
                z = int(m[y])
                if not seen[z]: seen[z] = True; o.append(z); stack.append(z)
        out.append(np.array(sorted(o), dtype=np.int64))
    return out

def reach_table(L, traces, budget):
    full = (1 << (budget + 1)) - 1
    reach = [1] * (len(L) + 1)
    for i in range(len(L) - 1, -1, -1):
        mk = reach[i + 1]
        for tr in traces:
            if L[i] * tr > budget: break
            mk |= (reach[i + 1] << (L[i] * tr)) & full
        reach[i] = mk
    return reach

def run_enum(row, orbs, vals, budget, kcap, w, targets, deadline, caps):
    """enumk.exe on orbits (index arrays, longest first) and vals = [(cost, supp, z)] sorted by cost.
    Returns (complete, [[(orbit, value index), ...], ...]): every candidate passing the floating-point filter."""
    nV = row.nV
    ind = np.zeros((len(orbs), nV))
    for i, o in enumerate(orbs): ind[i, o] = 1.0
    F = np.fft.fftn(ind.reshape((len(orbs),) + row.vshape), axes=tuple(range(1, 1 + len(row.vshape)))).reshape(len(orbs), nV)
    left_ms = max(50.0, (deadline - time.time()) * 1000)
    head = [nV, len(orbs), len(vals), budget, kcap, w, caps['list_nodes'] / 1e6 * 100, left_ms, caps['cand_cap'] * 4]
    osum = np.stack([F.real, F.imag], axis=2).ravel()
    vv = np.array([[c, s_, z.real, z.imag] for c, s_, z in vals], dtype=np.float64).ravel()
    path = os.path.join(HERE, 'tmp', f'{_TAG[0]}_enum.bin')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'wb') as f:
        f.write(np.concatenate([np.array(head, dtype=np.float64), np.asarray(targets, dtype=np.float64),
                                np.array([len(o) for o in orbs], dtype=np.float64), osum, vv]).astype('<f8').tobytes())
    out = subprocess.run([ENUMK, path], capture_output=True, text=True).stdout.split('\n')
    try: os.remove(path)
    except OSError: pass
    if not out[0].startswith('status'): raise Cut('list kernel failed')
    res = [[tuple(map(int, t.split(':'))) for t in line.split()[1:]] for line in out[2:] if line.startswith('x')]
    return out[0].split()[1] == 'complete', res

# ---------------------------------------------------------------- the contraction (trivial channel)
def contraction_list(row, deadline, caps, both_signs=True):
    """Every M-fixed integer c on V with |c| <= |U|, sum |c| <= k, c c^(-1) = n + lam |U| V. (complete, list)"""
    n, k, lam, nU, nV = row.n, row.k, row.lam, row.nU, row.nV
    s2 = n + lam * row.v
    s = math.isqrt(s2) if s2 >= 0 else -1
    if s < 0 or s * s != s2: return True, []
    M = set(row.units())
    for q in prime_factors(n): M &= generated(q, row.expV)
    orbs = orbits_of_maps(nV, [row.mulV(t) for t in sorted(M)])
    orbs.sort(key=len, reverse=True)
    L = [len(o) for o in orbs]
    Q = n + lam * nU
    if Q < 0: return True, []
    reach = reach_table(L, [a * a for a in range(1, nU + 1)], Q)
    tail = [0] * (len(L) + 1)
    for i in range(len(L) - 1, -1, -1): tail[i] = tail[i + 1] + L[i]
    out, c, nodes = [], np.zeros(nV, dtype=np.int64), [0]
    def leaf():
        F = np.fft.fftn(c.reshape(row.vshape))
        P = np.abs(F) ** 2
        want = np.full(P.shape, float(n)); want.flat[0] = float(s2)
        if np.abs(P - want).max() > 1e-6 * max(1, s2): return
        R = np.fft.ifftn(P).real; Ri = np.rint(R)
        assert np.abs(R - Ri).max() < 1e-4
        wantR = np.full(R.shape, lam * nU); wantR.flat[0] = n + lam * nU
        if (Ri.astype(np.int64) == wantR).all():
            out.append(c.copy())
            if len(out) > caps['contr_cap']: raise Cut('contraction list')
    def rec(i, rq, rs, supp):
        nodes[0] += 1
        if nodes[0] & 0x3ff == 0 and (time.time() > deadline or nodes[0] > caps['list_nodes']): raise Cut('contraction')
        if rq == 0:
            if rs == 0: leaf()
            return
        if i == len(L) or not (reach[i] >> rq) & 1: return
        if rs * rs > rq * tail[i]: return
        Li = L[i]
        amax = min(nU, math.isqrt(rq // Li), supp // Li)
        for a in range(-amax, amax + 1):
            c[orbs[i]] = a
            rec(i + 1, rq - Li * a * a, rs - Li * a, supp - Li * abs(a))
        c[orbs[i]] = 0
    signs = (s, -s) if (both_signs and s) else (s,)
    if ENGINE == 'rs':
        vals = [(a * a, abs(a), complex(a)) for a in sorted(range(-nU, nU + 1), key=lambda a: (a * a, a)) if a]
        targets = np.full(nV, float(n)); targets[0] = float(s2)
        try:
            ok, cands = run_enum(row, orbs, vals, Q, k, 1.0, targets, deadline, caps)
            for a in cands:
                c[:] = 0
                for i, vi in a: c[orbs[i]] = int(vals[vi][2].real)
                if int(c.sum()) in signs: leaf()
        except Cut:
            return False, out
        return ok, out
    try:
        for sg in signs: rec(0, Q, sg, k)
    except Cut:
        return False, out
    return True, out

# ---------------------------------------------------------------- one channel class
def value_set(row, u, B):
    """Nonzero reduced r in Z[zeta_u] with trace T(r) = Tr(r conj r) <= B that can be a fibre value:
    sorted list of (T, minimal support, r)."""
    d = phi(u)
    G = [[ramanujan(u, i - j) for j in range(d)] for i in range(d)]
    Gm = np.array(G, dtype=np.int64)
    Mx = row.nU // u
    if (2 * Mx + 1) ** u <= RAW_CAP:
        # few raw fibre patterns: X(h) = sum_j c_j zeta^j with |c_j| <= |U|/u; exact for every u
        C = np.array(list(itertools.product(range(-Mx, Mx + 1), repeat=u)), dtype=np.int64)
        R = C @ redmat(u)
        T = np.einsum('ni,ij,nj->n', R, Gm, R)
        S = np.abs(C).sum(axis=1)
        keep = (T > 0) & (T <= B) & (S <= row.k)
        R, T, S = R[keep], T[keep], S[keep]
        if len(R) == 0: return []
        uq, inv = np.unique(R, axis=0, return_inverse=True)
        inv = inv.ravel()
        ms = np.full(len(uq), 10**9, dtype=np.int64); np.minimum.at(ms, inv, S)
        tt = np.zeros(len(uq), dtype=np.int64); tt[inv] = T
        return sorted((int(t), int(s), tuple(int(x) for x in r)) for t, s, r in zip(tt, ms, uq))
    vecs = short_vectors(G, B, CAPS['value_cap'])
    pf = prime_factors(u)
    out = []
    if len(pf) == 1:
        p = pf[0]; step = u // p
    else:
        zs = [np.exp(2j * np.pi * j * np.arange(d) / u) for j in range(1, u) if math.gcd(j, u) == 1]
    for r in vecs:
        if not any(r): continue
        ra = np.array(r, dtype=np.int64)
        T = int(ra @ Gm @ ra)
        if T > B: continue
        if len(pf) == 1:
            raw = list(r) + [0] * (u - d)
            supp, ok = 0, True
            for j in range(step):
                sl = raw[j::step]
                lo, hi = -Mx - min(sl), Mx - max(sl)
                if lo > hi: ok = False; break
                best = min(sum(abs(a + sh) for a in sl) for sh in range(lo, hi + 1))
                supp += best
            if not ok: continue
        else:
            mx = max(abs(complex(ra @ z)) for z in zs)
            if mx > row.nU + 1e-6: continue
            supp = max(1, math.ceil(mx - 1e-6))
        if supp > row.k: continue
        out.append((T, supp, r))
    out.sort()
    return out

_CH_CACHE, _CO_CACHE = {}, {}
def channel_list(row, cl, deadline, caps):
    key = (row.n, row.k, tuple(row.vinv), cl['u'], row.nU // cl['u'])
    if key not in _CH_CACHE:
        if len(_CH_CACHE) > 40: _CH_CACHE.clear()
        try: _CH_CACHE[key] = channel_list_raw(row, cl, deadline, caps)
        except Cut as e: _CH_CACHE[key] = (False, None, dict(u=cl['u'], cut=str(e)))
    return _CH_CACHE[key]

def channel_list_raw(row, cl, deadline, caps):
    """Every X in Z[zeta_u][V] (as (N, nV, d) reduced integer coordinates) with X X^(-1) = n, fibre values,
    support <= k, and X^(t) = g_t X for the t used. Closed under translation. Returns (complete, array, info)."""
    n, k, nV = row.n, row.k, row.nV
    u = cl['u']; d = phi(u)
    T = row.admissible(u)
    Tn = [t for t in T if t % row.expV != 1 % row.expV]
    info = dict(u=u, T=len(T))
    zero = tuple([0] * len(row.vinv))
    if not Tn:
        mode, setups = 'C', [(zero, [np.array([h]) for h in range(nV)])]
    else:
        t0 = [t for t in Tn if math.gcd(t - 1, row.expV) == 1]
        if t0:
            mode = 'A'
            gens = Tn if len(Tn) <= 40 else Tn[:40]
            orbs = orbits_of_maps(nV, [row.mulV(t) for t in Tn])
            setups = [(zero, orbs)]
        else:
            mode = 'B'
            best = None
            for t in Tn[:60]:
                ncls = math.prod(math.gcd(t - 1, a) for a in row.vinv)
                norb = len(orbits_of_maps(nV, [row.mulV(t)]))
                if best is None or (norb, ncls) < best[0]: best = ((norb, ncls), t)
            t = best[1]
            setups = []
            for g in itertools.product(*[range(math.gcd(t - 1, a)) for a in row.vinv]):
                setups.append((g, orbits_of_maps(nV, [row.affV(t, g)])))
    info['mode'] = mode; info['orbits'] = max(len(o) for g, o in setups); info['classes'] = len(setups)
    budget = d * n
    Lmin = min(len(o) for g, orbs in setups for o in orbs)
    vals = value_set(row, u, budget // Lmin)
    info['values'] = len(vals)
    traces = sorted({v[0] for v in vals})
    zp = np.exp(2j * np.pi * np.arange(d) / u)
    vals = [(T_, s_, r_, complex(np.array(r_) @ zp)) for T_, s_, r_ in vals]
    tol = 1e-6 * max(1.0, n)
    RM = redmat(u)
    sols, nodes = [], [0]
    Xr = np.zeros((nV, d), dtype=np.int64)
    target = np.zeros((nV, d), dtype=np.int64); target[0, 0] = n
    def leaf():
        F = np.fft.fftn((Xr @ zp).reshape(row.vshape))
        if np.abs(np.abs(F) ** 2 - n).max() > 1e-6 * n: return
        a = np.zeros((nV, u)); a[:, :d] = Xr
        A = np.fft.fftn(a.reshape(row.vshape + (u,)))
        R = np.fft.ifftn(np.abs(A) ** 2).real; Ri = np.rint(R)
        assert np.abs(R - Ri).max() < 1e-4
        red = Ri.reshape(nV, u).astype(np.int64) @ RM
        if (red == target).all():
            sols.append(Xr.copy())
            if len(sols) * nV > caps['cand_cap'] * 4: raise Cut('list too long')
    for g, orbs in setups:
        orbs = sorted(orbs, key=len, reverse=True)
        L = [len(o) for o in orbs]
        reach = reach_table(L, traces, budget)
        assign = [None] * len(L)
        def rec(i, rem, supp, S):
            nodes[0] += 1
            if nodes[0] & 0x3ff == 0 and (time.time() > deadline or nodes[0] > caps['list_nodes']): raise Cut('channel nodes')
            if rem == 0:
                if abs(S.real * S.real + S.imag * S.imag - n) > tol: return     # trivial character of V: |sum X_h|^2 = n
                Xr[:] = 0
                for j in range(i):
                    if assign[j] is not None: Xr[orbs[j]] = assign[j]
                leaf(); return
            if i == len(L) or not (reach[i] >> rem) & 1: return
            assign[i] = None
            rec(i + 1, rem, supp, S)
            Li = L[i]
            for tr, s, r, z in vals:
                if Li * tr > rem: break
                if Li * s > supp: continue
                assign[i] = r
                rec(i + 1, rem - Li * tr, supp - Li * s, S + Li * z)
            assign[i] = None
        try:
            if ENGINE == 'rs':
                ok, cands = run_enum(row, orbs, [(tr, s_, z) for tr, s_, r, z in vals], budget, k,
                                     1.0 if d == 1 else 0.5, np.full(nV, float(n)), deadline, caps)
                nodes[0] += len(cands)
                for a in cands:
                    Xr[:] = 0
                    for i, vi in a: Xr[orbs[i]] = vals[vi][2]
                    leaf()
                if not ok: raise Cut('channel nodes')
            else:
                rec(0, budget, k, 0j)
        except Cut as e:
            info['cut'] = str(e); info['nodes'] = nodes[0]; info['normal'] = len(sols)
            return False, None, info
    info['nodes'] = nodes[0]; info['normal'] = len(sols)
    if not sols: return True, np.zeros((0, nV, d), dtype=np.int64), info
    S = np.array(sols)
    if mode == 'B' and len(S) * nV * nV * d <= 50_000_000:        # the other t: X^(t) = g X for some g
        keep = np.ones(len(S), dtype=bool)
        for t2 in Tn[:12]:
            if t2 == t: continue
            mt = row.mulV(t2)
            for i in range(len(S)):
                if not keep[i]: continue
                Xt = S[i][mt]                         # h -> X_(t h)
                keep[i] = any((Xt == S[i][row.addV[a]]).all() for a in range(nV))
        S = S[keep]; info['filtered'] = int(len(S))
    if mode != 'C':
        if len(S) * nV > caps['cand_cap'] * 4:
            info['cut'] = 'list too long'; return False, None, info
        allX = S[:, row.addV, :].reshape(len(S) * nV, nV, d)       # every translate
        allX = np.unique(allX.reshape(len(allX), -1), axis=0).reshape(-1, nV, d)
    else:
        allX = S
    info['all'] = int(len(allX))
    if len(allX) > caps['cand_cap']:
        info['cut'] = 'list too long'; return False, None, info
    return True, allX, info

def channel_to_E(row, cl, X):
    """E(x, h) = Tr(conj(chi(x)) X(h)): (N, nU * nV) int32."""
    u = cl['u']; d = phi(u)
    Rm = np.array([[ramanujan(u, i - int(e)) for i in range(d)] for e in range(u)], dtype=np.int64)   # (u, d)
    A = Rm[cl['ex']]                                    # (nU, d)
    E = np.einsum('xi,chi->cxh', A, X)
    return E.reshape(len(X), row.nU * row.nV)

# ---------------------------------------------------------------- order, checks, kernel
def subgroup_gen(row, W, c):
    """<W, c> for a subgroup W (frozenset of U-indices) and an element c."""
    out, cur = set(W), 0
    while True:
        cur = int(row.addU[cur, c])
        if cur in out: break
        out.update(int(row.addU[cur, w]) for w in W)
    return frozenset(out)

def coset_map(row, W):
    """x -> id of x + W^perp, W a subgroup of the dual (indices)."""
    sig = row.pair[sorted(W)].T                          # (nU, |W|)
    ids, cm = {}, []
    for x in range(row.nU):
        key = sig[x].tobytes()
        cm.append(ids.setdefault(key, len(ids)))
    assert len(ids) == len(W)
    return cm

def plan(row, classes, sizes, caps):
    """Order of the classes (indices into classes) and, per step, the subgroups completed at it."""
    cls_of = {}
    for i, cl in enumerate(classes):
        for m in cl['members']: cls_of[m] = i
    assigned_el = {0}
    done = [frozenset([0])]
    order, checks = [], []
    todo = set(range(len(classes)))
    W = frozenset([0])
    while todo:
        c0 = min(todo, key=lambda i: (classes[i]['u'], sizes[i], i))
        target = subgroup_gen(row, W, classes[c0]['rep'])
        while True:
            inside = [i for i in todo if classes[i]['rep'] in target]
            if not inside: break
            def gain(i):
                el = assigned_el | set(classes[i]['members'])
                return sum(1 for D in done[:60] if subgroup_gen(row, D, classes[i]['rep']) <= el)
            i = max(inside, key=lambda i: (-classes[i]['u'], gain(i), -sizes[i], -i))
            todo.discard(i); order.append(i)
            assigned_el |= set(classes[i]['members'])
            new = []
            for D in list(done):
                Wn = subgroup_gen(row, D, classes[i]['rep'])
                if Wn <= assigned_el and Wn not in done and Wn not in new: new.append(Wn)
            new.sort(key=len, reverse=True)
            if len(done) < caps['done_cap']: done.extend(new)
            checks.append(new[:caps['checks_per_step']])
        # the chain subgroup itself is always checked at the step that completes it (with every class present,
        # the last one is the whole dual: the exact test D in {0,+-1}, support k), whatever the caps dropped
        if target <= assigned_el:
            if target not in checks[-1]: checks[-1] = [target] + checks[-1][:caps['checks_per_step'] - 1]
            if target not in done: done.append(target)
        W = target
    return order, checks

def write_kernel_input(path, row, steps, caps):
    """steps: list of (E array (ncand, v) int32, [(ncos, bound, exact, cmap)], fibre table or None)."""
    parts = [np.array([row.v, row.nU, row.nV, row.k, len(steps), caps['max_sol'], caps['join_mtries'],
                       int(caps['join_sec'] * 1000)], dtype='<i4')]
    for E, chk, tab in steps:
        parts.append(np.array([len(E), len(chk)], dtype='<i4'))
        parts.append(np.ascontiguousarray(E, dtype='<i4').ravel())
        for ncos, bound, exact, cm in chk:
            parts.append(np.array([ncos, bound, int(exact)] + list(cm), dtype='<i4'))
        parts.append(np.array([0 if tab is None else len(tab)], dtype='<i4'))
        if tab is not None: parts.append(np.ascontiguousarray(tab, dtype='<i4').ravel())
    with open(path, 'wb') as f:
        for p in parts: f.write(p.tobytes())

def verify_sds(row, Dg):
    """Exact: Dg in {0, +-1} on G (flat, lexicographic), autocorrelation k at 0 and lam elsewhere."""
    A = np.array(Dg, dtype=np.int64).reshape(tuple(row.inv))
    if not np.isin(A, (-1, 0, 1)).all(): return False
    if int((A * A).sum()) != row.k: return False
    for g in itertools.product(*[range(a) for a in row.inv]):
        if not any(g): continue
        B = A
        for ax, sh in enumerate(g):
            if sh: B = np.roll(B, sh, axis=ax)
        if int((A * B).sum()) != row.lam: return False
    return True

def digits(Dg):
    return ''.join('0' if x == 0 else ('+' if x > 0 else '-') for x in Dg)

def decide(inv, k, lam, caps=None, sym=True, tag='row', keep_all=False):
    """Returns a dict: status in {none, exists, undecided}, reason, details."""
    caps = dict(CAPS, **(caps or {}))
    _TAG[0] = tag = '%s_%d' % (tag, os.getpid())
    t0 = time.time()
    row = Row(inv, k, lam)
    res = dict(inv=list(inv), k=k, lam=lam, n=row.n, U=row.uinv, V=row.vinv, status='undecided', reason='')
    if not row.P or row.nV == 1:
        res['reason'] = 'not applicable (gcd(v,n) = 1 or V trivial)'; return res
    deadline = t0 + caps['list_sec']
    ckey = (row.n, row.k, row.lam, row.nU, tuple(row.vinv), sym)
    if ckey not in _CO_CACHE:
        if len(_CO_CACHE) > 40: _CO_CACHE.clear()
        _CO_CACHE[ckey] = contraction_list(row, t0 + caps['list_sec'] * caps.get('contr_share', 0.5), caps, both_signs=not sym)
    okc, clist = _CO_CACHE[ckey]
    res['contraction'] = dict(complete=okc, count=len(clist))
    if okc and not clist:
        res.update(status='none', reason='no contraction (C10)', sec=round(time.time() - t0, 2)); return res
    classes = row.classes()
    classes.sort(key=lambda cl: (cl['u'], cl['rep']))
    lists, infos, cutcls = [], [], []
    for cl in classes:
        try:
            ok, X, info = channel_list(row, cl, deadline, caps)
        except Cut as e:
            ok, X, info = False, None, dict(u=cl['u'], cut=str(e))
        infos.append(info)
        if ok and len(X) == 0:
            res['channels'] = infos
            res.update(status='none', reason=f"no channel of order {cl['u']} (single channel)", sec=round(time.time() - t0, 2))
            return res
        lists.append(X if ok else None)
        if not ok: cutcls.append(cl['u'])
    res['channels'] = infos
    res['list_sec'] = round(time.time() - t0, 2)
    have = [i for i in range(len(classes)) if lists[i] is not None]
    # Contraction list cut: for small U the channels are still joined among themselves, with the fibre tables
    # only (they need no contraction); an empty join is a proof, anything else leaves the row undecided.
    no_contr = (not okc) or bool(caps.get('force_no_contr'))      # the flag is for the control only
    if no_contr and not (have and caps.get('tables', True) and 3 ** row.nU <= caps.get('table_cap', 60_000)):
        res['reason'] = 'contraction list cut'; res['sec'] = round(time.time() - t0, 2); return res
    # classes usable in the join: the search checks subgroups all of whose classes have lists
    sub = [classes[i] for i in have]
    sizes = [len(lists[i]) for i in have]
    order, checks = plan(row, sub, sizes, caps)
    nU = row.nU
    def colmajor(E):                                     # (N, nU*nV) by x then h -> sorted rows by h then x
        return np.unique(E.reshape(len(E), nU, row.nV).transpose(0, 2, 1).reshape(len(E), row.v), axis=0)
    steps, cells = [], 0
    if not no_contr:
        E0 = np.repeat(np.array(clist, dtype=np.int64)[:, None, :], nU, axis=1).reshape(len(clist), row.v)
        steps, cells = [(colmajor(E0), [], None)], E0.size
    # fibre tables (small U): after the classes assigned so far (a set A of characters, with the trivial one),
    # each column P(., h) must equal K_A f for some f in {0,+-1}^U, K_A(x, y) = sum over chi in A of chi(y - x).
    use_tab = caps.get('tables', True) and 3 ** nU <= caps.get('table_cap', 60_000)
    if use_tab:
        Fm = np.array(list(itertools.product((-1, 0, 1), repeat=nU)), dtype=np.int64)
        CH = np.exp(2j * np.pi * row.pair / row.expU)
        Aset = [] if no_contr else [0]
    stab = list(range(nU))                               # translations of U not yet used up
    for pos, i in enumerate(order):
        E = channel_to_E(row, sub[i], lists[have[i]])
        if sym and len(stab) > 1 and len(E) * len(stab) <= 2_000_000:
            # one representative per orbit of stab on this class's list; then stab := stab cap ker chi.
            # Sound: translating D by x0 in U multiplies X_chi by chi(x0), and the list is closed under that.
            A = E.reshape(len(E), nU, row.nV)
            key = {}
            for j in range(len(A)):
                can = min(A[j][row.addU[x0]].tobytes() for x0 in stab)
                key.setdefault(can, j)
            E = E[sorted(key.values())]
            ex = sub[i]['ex']
            stab = [x0 for x0 in stab if ex[x0] == 0]
        chk = []
        for W in ([] if no_contr else checks[pos]):
            full = len(W) == nU
            chk.append((len(W), nU // len(W), full, coset_map(row, W)))
        tab = None
        if use_tab:
            Aset = Aset + list(sub[i]['members'])
            if no_contr or not (pos == len(order) - 1 and len(sub) == len(classes)):
                K = np.rint((CH[Aset].conj().T @ CH[Aset]).real).astype(np.int64)
                tab = np.unique(Fm @ K, axis=0)
        steps.append((colmajor(E), chk, tab))
        cells += E.size
    res['join'] = dict(classes=len(sub), of=len(classes), cands=[len(s[0]) for s in steps],
                       checks=[len(s[1]) for s in steps], tables=[0 if s[2] is None else len(s[2]) for s in steps])
    if cells > caps['cand_cells']:
        res['reason'] = 'candidate lists too large for the join'; res['sec'] = round(time.time() - t0, 2); return res
    path = os.path.join(HERE, 'tmp', f'{tag}.bin')
    os.makedirs(os.path.dirname(path), exist_ok=True)
    write_kernel_input(path, row, steps, caps)
    out = subprocess.run([KERNEL, path], capture_output=True, text=True).stdout.split('\n')
    try: os.remove(path)
    except OSError: pass
    if not out[0].startswith('status'):
        res['reason'] = 'kernel failed'; return res
    status = out[0].split()[1]
    m = re.match(r'tries (\d+) nodes (\d+) nsol (\d+) ms (\d+)', out[1])
    tries, nodes, nsol, ms = map(int, m.groups())
    res['join'].update(status=status, tries=tries, nodes=nodes, nsol=nsol, ms=ms)
    complete_classes = len(sub) == len(classes)
    if no_contr:
        if nsol == 0 and status == 'complete':
            res.update(status='none', reason=f'join without the contraction empty ({len(sub)} of {len(classes)} classes)')
        else:
            res['reason'] = 'contraction list cut' + ('; join of the channels alone not empty' if status != 'cut' else '; join cut')
    elif nsol == 0 and status == 'complete':
        res.update(status='none', reason='join empty' if complete_classes else
                   f'partial join empty ({len(sub)} of {len(classes)} classes)')
    elif complete_classes and nsol > 0:
        sets = []
        for line in out[2:]:
            if not line.startswith('sol'): continue
            pick = [int(x) for x in line.split()[1:]]
            P = sum(steps[s][0][pick[s]].astype(np.int64) for s in range(len(steps)))
            assert (P % nU == 0).all()
            Dg = row.to_G((P // nU).reshape(row.nV, nU).T)
            assert verify_sds(row, Dg), 'join produced a non-SDS'
            sets.append(digits(Dg))
            if not keep_all: break
        res.update(status='exists', reason='set found and verified', set=sets[0])
        if keep_all: res['sets'] = sets
        if status != 'complete': res['join']['note'] = 'search stopped after a set was found'
    else:
        why = []
        if cutcls: why.append('channel lists cut for orders ' + ','.join(map(str, sorted(set(cutcls)))))
        if status != 'complete': why.append('join cut')
        res['reason'] = '; '.join(why)
    res['sec'] = round(time.time() - t0, 2)
    return res

def parse_key(key):
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', key)
    return [int(x) for x in m.group(4).split(',')], int(m.group(2)), int(m.group(3))

if __name__ == '__main__':
    # join.py v k lam a1,a2,...   (one row, verbose)
    v, k, lam = map(int, sys.argv[1:4]); inv = [int(x) for x in sys.argv[4].split(',')]
    allsets = '--all' in sys.argv
    r = decide(inv, k, lam, sym=('--nosym' not in sys.argv), keep_all=allsets,
               caps=dict(list_sec=120, join_sec=120, max_sol=10**8 if allsets else 1))
    sets = r.pop('sets', None)
    print(json.dumps(r, indent=1, default=str))
    if sets is not None: print('sets returned:', len(sets))
