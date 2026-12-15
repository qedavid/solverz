"""Constructed positive controls: Singer difference sets, twin prime (power) difference sets, complements, G - 2D."""
import sys, math, itertools, random
from controls import control, is_sds
from indep import Grp

def prim_poly(p, N):
    """a primitive monic polynomial of degree N over GF(p), as coefficient list c0..c_{N-1} (x^N = -sum c_i x^i)"""
    rng = random.Random(1)
    while True:
        c = [rng.randrange(p) for _ in range(N)]
        if c[0] == 0: continue
        # powers of x
        cur = [0] * N; cur[0] = 1; order = 0
        one = tuple(cur)
        while True:
            # multiply by x
            top = cur[-1]; cur = [0] + cur[:-1]
            cur = [(cur[i] - top * c[i]) % p for i in range(N)]
            order += 1
            if tuple(cur) == one: break
            if order > p ** N: break
        if order == p ** N - 1: return c

def singer(p, r, kdim):
    """PG(kdim-1, q), q = p^r: D in Z_v, v = (q^kdim - 1)/(q - 1)"""
    q = p ** r; N = r * kdim; c = prim_poly(p, N)
    Q = p ** N - 1
    pw = []; cur = [0] * N; cur[0] = 1
    for i in range(Q):
        pw.append(tuple(cur))
        top = cur[-1]; cur = [0] + cur[:-1]; cur = [(cur[j] - top * c[j]) % p for j in range(N)]
    v = (q ** kdim - 1) // (q - 1)
    D = []
    for i in range(v):
        t = [0] * N
        for j in range(kdim):
            y = pw[(i * q ** j) % Q]
            t = [(a + b) % p for a, b in zip(t, y)]
        if not any(t): D.append(i)
    return v, D

def gf9():
    els = [(a, b) for a in range(3) for b in range(3)]   # a + b i, i^2 = -1
    mul = lambda x, y: ((x[0] * y[0] - x[1] * y[1]) % 3, (x[0] * y[1] + x[1] * y[0]) % 3)
    sq = {mul(x, x) for x in els if x != (0, 0)}
    chi = lambda x: 0 if x == (0, 0) else (1 if x in sq else -1)
    return els, chi

def qchar_prime(p):
    sq = {x * x % p for x in range(1, p)}
    return lambda x: 0 if x % p == 0 else (1 if x % p in sq else -1)

def twin(q):
    """twin prime power DS in GF(q) x GF(q+2): returns fac, D as list of coordinate tuples"""
    def field(r):
        if r == 9:
            els, chi = gf9(); return [list(e) for e in els], [3, 3], chi
        chi = qchar_prime(r); return [[x] for x in range(r)], [r], (lambda x, chi=chi: chi(x[0]))
    A, fa, ca = field(q); B, fb, cb = field(q + 2)
    D = []
    for x in A:
        for y in B:
            if not any(y) or (any(x) and ca(tuple(x)) * cb(tuple(y)) == 1):
                D.append(tuple(x) + tuple(y))
    return fa + fb, D

def run(name, fac, D, log, signs=None):
    G = Grp(fac); v = len(G.el)
    Dd = {tuple(x): 1 for x in D} if signs is None else signs
    k = len(Dd)
    # lambda from one nonzero shift
    g = next(x for x in G.el if any(x))
    lam = sum(s * Dd.get(G.add(x, g), 0) for x, s in Dd.items())
    if not is_sds(G, Dd, k, lam): print(name, 'NOT AN SDS'); return
    control(name, fac, v, k, lam, Dd, log)
    # complement (difference set only) and G - 2D
    if signs is None:
        comp = {x: 1 for x in G.el if x not in Dd}
        lamc = sum(s * comp.get(G.add(x, g), 0) for x, s in comp.items())
        control(name + "-compl", fac, v, len(comp), lamc, comp, log)
        pm = {x: (-1 if x in Dd else 1) for x in G.el}
        lampm = sum(s * pm.get(G.add(x, g), 0) for x, s in pm.items())
        control(name + "-G-2D", fac, v, v, lampm, pm, log)

if __name__ == '__main__':
    log = open('controls_constructed.out', 'a')
    which = sys.argv[1:]
    for (p, r, kd) in [(2, 1, 4), (2, 2, 3), (3, 1, 4), (2, 1, 6), (2, 2, 4), (3, 2, 3), (5, 1, 4), (7, 1, 4), (3, 1, 6), (2, 4, 3)]:
        tag = 'singer-PG(%d,%d)' % (kd - 1, p ** r)
        if which and tag not in which and 'singer' not in which: continue
        v, D = singer(p, r, kd)
        if v > 500: continue
        run(tag, [v], [(x,) for x in D], log)
    for q in (3, 5, 7, 9, 11, 17):
        tag = 'twin-%d' % q
        if which and tag not in which and 'twin' not in which: continue
        fac, D = twin(q)
        run(tag, fac, D, log)
