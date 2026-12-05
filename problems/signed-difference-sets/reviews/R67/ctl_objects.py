"""H96 control: every stored object (worktree objects/) where the index-q reduction applies must satisfy its
conclusions. Exact integer arithmetic. For each object: exact SDS check; gcd(v,n)=1; each prime q with q^2 | e whose
maximal q-power occurs in exactly one cyclic factor; M1 = {t in M : t = 1 mod e/q, t != 1 mod e} nonempty. Then find a
translate fixed by all of M and check (i) D constant on x + P for x outside G', (ii) D'D'* - n d_0 constant on P-cosets."""
import sys, os, re, math, itertools
import numpy as np
OBJ = r"problems/signed-difference-sets/objects"
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from q2check import primes

def mgroup_units(e, n):
    U = {t for t in range(1, e + 1) if math.gcd(t, e) == 1}
    U = {t % e for t in U}
    for p in primes(n):
        U &= {pow(p, f, e) for f in range(e)}
    return sorted(U)

def load(path):
    L = open(path).read().split('\n')
    m = re.match(r"(\S+) \((\d+),(\d+),(-?\d+)\)", L[0])
    inv = tuple(int(x) for x in m[1].replace('C', '').split('x'))
    D = {}
    for l in L[1:]:
        p = l.split()
        if not p: continue
        D[tuple(int(x) for x in p[:-1])] = 1 if p[-1] == '+' else -1
    assert int(m[2]) == math.prod(inv)
    return inv, int(m[3]), int(m[4]), D

def run(path, verbose=False):
    inv, k, lam, D = load(path); v = math.prod(inv); n = k - lam
    if math.gcd(v, n) != 1: return None
    e = math.lcm(*inv); app = []
    for q in primes(e):
        a = 0
        while e % q ** (a + 1) == 0: a += 1
        if a < 2: continue
        if sum(1 for m in inv if m % q ** a == 0) != 1: continue
        M = mgroup_units(e, n); M1 = [t for t in M if t % (e // q) == 1 and t != 1 % e]
        if M1: app.append((q, M))
    if not app: return None
    els = list(itertools.product(*[range(m) for m in inv])); ix = {x: i for i, x in enumerate(els)}
    vec = np.zeros(v, dtype=np.int64)
    for x, s in D.items(): vec[ix[x]] = s
    add = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, inv))
    sub = lambda x, y: tuple((a - b) % m for a, b, m in zip(x, y, inv))
    # exact SDS check
    pts = list(D.items()); ac = {}
    for x, s in pts:
        for y, t in pts:
            g = sub(x, y); ac[g] = ac.get(g, 0) + s * t
    z = tuple(0 for _ in inv)
    sds = len(D) == k and ac.get(z) == k and all(ac.get(g, 0) == lam for g in els if g != z)
    res = []
    for q, M in app:
        h = e // q
        fixed = None
        for a in els:
            if all(D.get(add(tuple(t * xi % m for xi, m in zip(x, inv)), a), 0) == D.get(add(x, a), 0) for t in M for x in els):
                fixed = a; break
        if fixed is None: res.append((q, 'NO FIXED TRANSLATE')); continue
        E = {x: D.get(add(x, fixed), 0) for x in els}
        Pset = {tuple(h * xi % m for xi, m in zip(x, inv)) for x in els}
        Gp = [x for x in els if all(h * xi % m == 0 for xi, m in zip(x, inv))]
        Gps = set(Gp)
        c1 = all(E[add(x, p)] == E[x] for x in els if x not in Gps for p in Pset)
        # D'D'* - n d_0 on G'
        Dp = {x: E[x] for x in Gp if E[x]}
        f = {g: 0 for g in Gp}
        for x, s in Dp.items():
            for y, t in Dp.items(): f[sub(x, y)] += s * t
        f[z] -= n
        c2 = all(f[add(g, p)] == f[g] for g in Gp for p in Pset)
        res.append((q, len(Pset), len(M), fixed, c1, c2))
    return dict(file=os.path.basename(path), inv=inv, k=k, lam=lam, n=n, sds=sds, res=res)

if __name__ == '__main__':
    files = sorted(f for f in os.listdir(OBJ) if re.match(r'O\d+\.txt$', f))
    cnt = 0
    for f in files:
        r = run(os.path.join(OBJ, f))
        if r: cnt += 1; print(r)
    print('applicable objects', cnt, 'of', len(files))
