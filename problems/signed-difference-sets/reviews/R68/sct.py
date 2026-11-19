"""H100 independent engine (own code; shares nothing with transfer C, T-A5, O3, O4).
Value model: for each Galois class [a] of nontrivial characters (order w), chi_a(D) = alpha, alpha from a list L_w
of elements of Z[zeta_w] (coefficient vectors in powers of zeta_w); chi_a^t(D) = sigma_t(alpha).
Fourier inversion with exact integers: |Q| Y(y) = s + sum_classes Tr(alpha zeta_w^(-<a,y>)),
Tr(sum c_i zeta^i) = sum c_i c_w(i), c_w(m) = sum_{d | gcd(w,m)} mu(w/d) d.
BFS over a chain of quotients Q = prod Z_{e_i} (e_i | m_i), one prime step at a time; per node a vectorised DFS over the
new classes with per-point interval pruning (|V| <= v), then exact divisibility V = |Q+| Y+.  Nodes kept up to
translation.  Exhaustive unless it raises (cap / time)."""
import math, itertools, time
import numpy as np

def mobius(n):
    r, p = 1, 2
    while p * p <= n:
        if n % p == 0:
            n //= p
            if n % p == 0: return 0
            r = -r
        p += 1
    return -r if n > 1 else r

def ramsum(w, m):
    g = math.gcd(w, m % w) if m % w else w
    return sum(mobius(w // d) * d for d in range(1, g + 1) if g % d == 0)

def rigid_list(w, rn):
    """rn * (all roots of unity of Q(zeta_w)) as coefficient vectors of length w."""
    out = []
    for j in range(w):
        for sg in ((1,) if w % 2 == 0 else (1, -1)):
            c = [0] * w; c[j] = sg * rn; out.append(c)
    return out

def mul(a, b, w):
    c = [0] * w
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y: c[(i + j) % w] += x * y
    return c

def n100_list(w):
    """{alpha in Z[zeta_w] : alpha conj(alpha) = 100}, w a power of 2 (hand derivation): w = 1, 2: +-10;
    w >= 4: zeta^j * 2 * (2+i)^a (2-i)^(2-a), i = zeta^(w/4)."""
    if w <= 2:
        return [[10] + [0] * (w - 1), [-10] + [0] * (w - 1)] if w == 2 else [[10], [-10]]
    q = w // 4; base = []
    for (x, y) in ((5, 0), (3, 4), (3, -4)):          # (2+i)^a (2-i)^(2-a) = x + y i
        c = [0] * w; c[0] += 2 * x; c[q] += 2 * y; base.append(c)
    out = []
    for b in base:
        for j in range(w):
            z = [0] * w; z[j] = 1; out.append(mul(b, z, w))
    return out

class Group:
    def __init__(self, dims):
        self.m = list(dims); self.r = len(dims); self.v = math.prod(dims)
        E = 1
        for t in dims: E = E * t // math.gcd(E, t)
        self.E = E

def points(e):
    return np.array(list(itertools.product(*[range(t) for t in e])), dtype=np.int64).reshape(-1, len(e))

def index_of(P, e):
    idx = np.zeros(len(P), dtype=np.int64)
    for i, t in enumerate(e): idx = idx * t + (P[:, i] % t)
    return idx

def classes_new(G, e_old, e_new):
    """Galois classes of characters a of G trivial on ker(G->Q_new) but not on ker(G->Q_old). a_i in (m_i/e_i) Z."""
    seen = set(); out = []
    rng = [range(0, G.m[i], G.m[i] // e_new[i]) for i in range(G.r)]
    for a in itertools.product(*rng):
        if all(a[i] % (G.m[i] // e_old[i]) == 0 for i in range(G.r)): continue
        if a in seen: continue
        w = 1
        for i in range(G.r):
            o = G.m[i] // math.gcd(G.m[i], a[i]); w = w * o // math.gcd(w, o)
        for t in range(1, w + 1):
            if math.gcd(t, w) == 1: seen.add(tuple((t * a[i]) % G.m[i] for i in range(G.r)))
        out.append((a, w))
    return out

def contrib(G, a, w, P, L):
    """matrix |L| x |P|: Tr(alpha zeta_w^(-<a,y>)) at the quotient points P (coordinates mod e_i)."""
    ex = np.zeros(len(P), dtype=np.int64)
    for i in range(G.r): ex += P[:, i] * a[i] * (G.E // G.m[i])
    assert np.all((ex * w) % G.E == 0)
    ex = (ex * w // G.E) % w
    tr = np.array([ramsum(w, mm) for mm in range(w)], dtype=np.int64)
    Lm = np.array(L, dtype=np.int64)                      # |L| x w
    Tm = np.array([[tr[(i - x) % w] for x in range(w)] for i in range(w)], dtype=np.int64)  # i, x
    return (Lm @ Tm)[:, ex]

def default_chain(dims):
    ch = []
    for j in sorted(range(len(dims)), key=lambda j: dims[j]):
        t = dims[j]; p = 2
        while t > 1:
            while t % p == 0: ch.append((j, p)); t //= p
            p += 1
    return ch

def greedy_chain(dims):
    """my own chain choice: at each step the prime step whose new classes have the smallest sum of log2 lcm(2,w)."""
    G = Group(dims); e = [1] * G.r; ch = []
    while e != list(dims):
        best = None
        for j in range(G.r):
            if e[j] == dims[j]: continue
            r = dims[j] // e[j]; p = next(q for q in range(2, r + 1) if r % q == 0)
            en = list(e); en[j] *= p
            cost = sum(math.log2(w if w % 2 == 0 else 2 * w) for a, w in classes_new(G, e, en))
            if best is None or cost < best[0]: best = (cost, j, p)
        ch.append((best[1], best[2])); e[best[1]] *= best[2]
    return ch

def canon(Y, T):
    M = Y[T].astype(np.int16)
    return min(row.tobytes() for row in M)

CHUNK = 20_000_000   # int32 entries per expansion chunk (80 MB); fcap counts int32 entries kept
def run(dims, k, lam, lists, chain=None, cap=2_000_000, fcap=100_000_000, tlimit=None, log=print, keep=False, mult=False, counts=False):
    """lists(w) -> value list for order w.  Returns (solutions, per-level node counts[, levels])."""
    G = Group(dims); v = G.v; n = k - lam; s2 = k + lam * (v - 1); s = math.isqrt(s2)
    assert s * s == s2
    t0 = time.time(); chain = chain or greedy_chain(dims)
    e = [1] * G.r; level = {np.array([s], dtype=np.int16).tobytes(): None}; stats = []; levels = []
    try:
      for (j, p) in chain:
        e_new = list(e); e_new[j] *= p; w_old = math.prod(e); w_new = math.prod(e_new)
        P = points(e_new); proj = index_of(P, e)
        T = np.array([index_of(P + P[t][None, :], e_new) for t in range(len(P))])
        if mult:   # orbits under y -> u*y + t, u a unit mod exp G (automorphisms of every coordinate quotient)
            T = np.concatenate([T[:, index_of(P * u, e_new)] for u in range(1, G.E) if math.gcd(u, G.E) == 1])
        cls = classes_new(G, e, e_new)
        mats = [contrib(G, a, w, P, lists(w)).astype(np.int32) for (a, w) in cls]
        mats.sort(key=lambda M: -M.shape[0])
        lo = [M.min(axis=0) for M in mats]; hi = [M.max(axis=0) for M in mats]
        suf_lo = [np.zeros(w_new, dtype=np.int64)]; suf_hi = [np.zeros(w_new, dtype=np.int64)]
        for i in range(len(mats) - 1, -1, -1):
            suf_lo.insert(0, suf_lo[0] + lo[i]); suf_hi.insert(0, suf_hi[0] + hi[i])
        new = {}
        for kb in level:
            Y = np.frombuffer(kb, dtype=np.int16).astype(np.int64)
            F = (w_old * Y[proj])[None, :].astype(np.int32)
            for i, M in enumerate(mats):
                CH = max(1, CHUNK // (M.shape[0] * w_new)); parts = []; tot = 0
                for c0 in range(0, len(F), CH):
                    Fc = (F[c0:c0 + CH, None, :] + M[None, :, :]).reshape(-1, w_new)
                    ok = np.all(Fc + suf_lo[i + 1][None, :] <= v, axis=1) & np.all(Fc + suf_hi[i + 1][None, :] >= -v, axis=1)
                    parts.append(Fc[ok]); tot += int(ok.sum())
                    if tot * w_new > fcap: raise RuntimeError("fcap")
                    if tlimit and time.time() - t0 > tlimit: raise RuntimeError("time")
                F = np.concatenate(parts) if parts else np.zeros((0, w_new), dtype=np.int32)
                if len(F) == 0: break
            if len(F):
                F = F[np.all(F % w_new == 0, axis=1)] // w_new
                if counts and len(F):   # plus/minus/zero counts (lemma-free): P_y - M_y = Y, P_y + M_y + Z_y = c
                    c = v // w_new; pp = (k + s) // 2; qq = (k - s) // 2; F64 = F.astype(np.int64)
                    ok = (np.maximum(F64, 0).sum(1) <= pp) & (np.maximum(-F64, 0).sum(1) <= qq)
                    ok &= (((c + F64) // 2).sum(1) >= pp) & (((c - F64) // 2).sum(1) >= qq)
                    ok &= ((c - np.abs(F64)) % 2).sum(1) <= v - k
                    F = F[ok]
                for Yp in F:
                    cb = canon(Yp, T)
                    if cb not in new:
                        new[cb] = None
                        if len(new) > cap: raise RuntimeError("cap")
            if tlimit and time.time() - t0 > tlimit: raise RuntimeError("time")
        level = new; e = e_new
        stats.append(("x".join(map(str, e)), len(level), len(cls), round(time.time() - t0, 1)))
        if keep: levels.append((list(e), set(level)))
        if log: log(f"  {stats[-1]}")
        if not level: break
    except RuntimeError as ex:
        ex.levels = levels; raise
    sols = [np.frombuffer(kb, dtype=np.int16).astype(np.int64) for kb in level] if e == list(dims) else []
    return (sols, stats, levels) if keep else (sols, stats)

def is_sds(D, dims, k, lam):
    """exact: entries in {0,+-1}, support k, every nontrivial shift autocorrelation = lam."""
    A = np.asarray(D, dtype=np.int64).reshape(dims)
    if not np.all(np.isin(A, [-1, 0, 1])) or int(np.abs(A).sum()) != k: return False
    for sh in itertools.product(*[range(t) for t in dims]):
        if any(sh) and int((A * np.roll(A, sh, axis=tuple(range(len(dims))))).sum()) != lam: return False
    return True
