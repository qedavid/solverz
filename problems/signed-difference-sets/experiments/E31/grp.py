"""Finite abelian groups prod Z_m as index arrays; subgroups; types; SDS objects."""
import numpy as np, re, glob, os, itertools, collections

def factorint(n):
    out = {}; p = 2
    while p * p <= n:
        while n % p == 0: out[p] = out.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out

ROOT = os.path.join(os.path.dirname(__file__), '..', '..')

class Grp:
    def __init__(self, ms):
        self.ms = list(ms); self.v = int(np.prod(ms)) if ms else 1
        self.elts = list(itertools.product(*[range(m) for m in ms]))
        self.idx = {e: i for i, e in enumerate(self.elts)}
        E = np.array(self.elts, dtype=np.int64).reshape(self.v, len(ms))
        self.E = E
        mods = np.array(ms, dtype=np.int64)
        S = (E[:, None, :] + E[None, :, :]) % mods
        w = np.array([int(np.prod(ms[i+1:])) for i in range(len(ms))], dtype=np.int64)
        self.w = w
        self.add = (S * w).sum(-1)
        self.neg = (((-E) % mods) * w).sum(-1)
        # order of each element
        self.order = np.ones(self.v, dtype=np.int64)
        for i in range(self.v):
            o = 1; x = i
            while x != 0:
                x = self.add[x, i]; o += 1
            self.order[i] = o
    def mult(self, j):
        """index array of x -> j x"""
        return ((self.E * j) % np.array(self.ms)) @ self.w

def load_object(path):
    lines = open(path, encoding='utf-8').read().split('\n')
    h = lines[0].split()
    ms = [int(x) for x in re.findall(r'C(\d+)', h[0])]
    v, k, l = map(int, re.findall(r'-?\d+', ' '.join(h[1:]))[:3])
    G = Grp(ms)
    D = np.zeros(G.v, dtype=np.int64)
    for ln in lines[1:]:
        p = ln.split()
        if not p: continue
        c = tuple(int(x) for x in p[:-1]); s = p[-1]
        D[G.idx[c]] = 1 if s in ('+', '1', '+1') else -1
    return G, D, (v, k, l)

def autocorr(G, D):
    return (D[:, None] * D[G.add]).sum(0)

def is_sds(G, D, k, l):
    a = autocorr(G, D)
    return int((D != 0).sum()) == k and all(a[1:] == l)

def subgroups(G, max_count=None):
    """All subgroups as sorted index arrays: closure of S by one more generator."""
    triv = np.array([0], dtype=np.int64)
    seen = {triv.tobytes(): triv}; frontier = [triv]
    while frontier:
        nf = []
        for S in frontier:
            inS = np.zeros(G.v, bool); inS[S] = True
            done = inS.copy()
            for g in range(G.v):
                if done[g]: continue
                parts = [S]; e = g
                while not inS[e]:
                    parts.append(G.add[S, e]); e = G.add[e, g]
                T = np.sort(np.concatenate(parts))
                done[G.add[S, g]] = True
                kk = T.tobytes()
                if kk not in seen:
                    seen[kk] = T; nf.append(T)
                    if max_count and len(seen) > max_count: return None
        frontier = nf
    return list(seen.values())

def ptype_counts(sizes_by_j, p):
    """sizes_by_j[j] = |P[p^j]| for j=0..J; return partition."""
    import math
    s = [round(math.log(x, p)) for x in sizes_by_j]
    conj = [s[j] - s[j-1] for j in range(1, len(s))]
    conj = [c for c in conj if c > 0]
    # partition from conjugate
    if not conj: return ()
    lam = [sum(1 for c in conj if c >= i) for i in range(1, conj[0] + 1)]
    return tuple(lam)

def type_of_sub(G, N):
    """type of subgroup N: dict p -> partition"""
    n = len(N); out = {}
    for p, e in factorint(n).items():
        sizes = [int(((G.order[N] % p**j) == 0).sum()) if False else 0 for j in range(e + 1)]
        sizes = []
        for j in range(e + 1):
            m = G.mult(p**j)
            # |N[p^j]| = #{x in N : p^j x = 0}
            sizes.append(int((m[N] == 0).sum()))
        out[p] = ptype_counts(sizes, p)
    return out

def type_of_quot(G, N):
    inN = np.zeros(G.v, bool); inN[N] = True
    q = G.v // len(N); out = {}
    for p, e in factorint(q).items():
        sizes = []
        for j in range(e + 1):
            m = G.mult(p**j)
            sizes.append(int(inN[m].sum()) // len(N))
        out[p] = ptype_counts(sizes, p)
    return out

def type_of_ms(ms):
    out = collections.defaultdict(list)
    for m in ms:
        for p, e in factorint(m).items(): out[p].append(e)
    return {p: tuple(sorted(v, reverse=True)) for p, v in out.items()}

def tstr(t):
    return '·'.join(f"{p}^{list(t[p])}" for p in sorted(t) if t[p]) or '1'

def coset_labels(G, N):
    lab = -np.ones(G.v, dtype=np.int64); reps = []
    for x in range(G.v):
        if lab[x] < 0:
            lab[G.add[N, x]] = len(reps); reps.append(x)
    return lab, reps
