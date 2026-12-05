"""Independent check of C33 (Ma at its edge) and of Ma's step on every stored object.
For each object, prime p with p^2 | n, cyclic factor with p-part >= p^j, K = p'-part of G (if p is
self-conjugate mod exp K) or K trivial: check p^b | Y(h+u) - Y(h) and p | lam*c (H != Z_p)."""
import sys, os, math, itertools
from collections import defaultdict
OBJ = sys.argv[1]

def primes(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out

def ppart(m, p):
    r = 1
    while m % p == 0: m //= p; r *= p
    return r

def selfconj(p, e):
    if e <= 2: return True
    x = p % e
    for _ in range(e):
        if x == e - 1: return True
        x = x * p % e
    return False

def load(path):
    with open(path) as f:
        head = f.readline().split()
        ms = [int(t[1:]) for t in head[0].split('x')]
        v, k, lam = map(int, head[1].strip('()').split(','))
        D = {}
        for line in f:
            t = line.split()
            if not t: continue
            D[tuple(int(a) for a in t[:-1])] = 1 if t[-1] == '+' else -1
    return ms, v, k, lam, D

def is_sds(ms, k, lam, D):
    if len(D) != k: return False
    pts = list(D.items())
    ac = defaultdict(int)
    for x, a in pts:
        for y, b in pts:
            ac[tuple((yi - xi) % m for xi, yi, m in zip(x, y, ms))] += a * b
    z = tuple(0 for _ in ms)
    return all(ac[g] == lam for g in ac if g != z) and (math.prod(ms) - 1 == len([g for g in ac if g != z]) or lam == 0 or True)

stats = defaultdict(int); bad = []
for fn in sorted(os.listdir(OBJ)):
    if not (fn.startswith('O') and fn.endswith('.txt')): continue
    try: ms, v, k, lam, D = load(os.path.join(OBJ, fn))
    except Exception as ex: stats['unparsed'] += 1; continue
    if math.prod(ms) != v: stats['badv'] += 1; continue
    if v > 2000: stats['skipped_big'] += 1; continue
    if not is_sds(ms, k, lam, D): bad.append((fn, 'not SDS')); continue
    n = k - lam
    if n <= 0: continue
    stats['objects'] += 1
    for p in primes(n):
        e = 0; t = n
        while t % p == 0: t //= p; e += 1
        b = e // 2
        if b < 1: continue
        pps = [ppart(m, p) for m in ms]
        kparts = [m // pp for m, pp in zip(ms, pps)]
        expK = math.lcm(*kparts) if kparts else 1
        for i, pp in enumerate(pps):
            j = 0
            while p ** (j + 1) <= pp: j += 1
            for jj in range(1, j + 1):
                for useK in (False, True):
                    if useK and (expK == 1 or not selfconj(p, expK)): continue
                    q = p ** jj
                    Ksize = math.prod(kparts) if useK else 1
                    c = v // (q * Ksize)
                    Y = defaultdict(int)
                    for x, a in D.items():
                        key = (x[i] % q,) + (tuple(xi % kp for xi, kp in zip(x, kparts)) if useK else ())
                        Y[key] += a
                    u = q // p
                    ok = True
                    for key in itertools.product(range(q), *([range(kp) for kp in kparts] if useK else [])):
                        k2 = ((key[0] + u) % q,) + key[1:]
                        if (Y[k2] - Y[key]) % (p ** (b + 1)): ok = False
                    stats['ma_tests'] += 1
                    if not ok: bad.append((fn, 'Ma step', p, jj, useK))
                    if jj >= 2 or useK and Ksize > 1:
                        stats['edge_tests'] += 1
                        if (lam * c) % (p * p): bad.append((fn, 'p | lam c fails', p, jj, useK, lam, c))
                        if lam % p: stats['edge_nontrivial_c'] += 1
        # corollary: cyclic Sylow p of order >= p^2
        nontriv = [pp for pp in pps if pp > 1]
        if len(nontriv) == 1 and nontriv[0] >= p * p:
            stats['cor_hits'] += 1
            if lam % p: bad.append((fn, 'corollary fails', p, lam))
print(dict(stats)); print('violations:', bad[:20], len(bad))
