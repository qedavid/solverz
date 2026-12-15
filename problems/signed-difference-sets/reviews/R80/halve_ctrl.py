"""Positive control for halve.py: the actual halved contractions Z^1 of O130 and O215 (every rho of top order) must be found."""
import sys, os, itertools, math, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from obj import load
from halve import search
def run(name, p, m):
    o = load(name); D = o['D']; Uf, Vf = o['Uf'], o['Vf']; lam = o['lam']; q = math.prod(Vf)
    Us = list(itertools.product(*[range(t) for t in Uf])); oU = len(Us); Dm = D.reshape(oU, q)
    s = int(D.sum()); eU = max(Uf); A = eU // 2; box = oU // eU; mu = lam * oU // (2 * eU)
    sols, nodes, K = search(A, q, p, box, abs(s) // 2, mu, m)
    S = {tuple(z.flatten()) for z in sols}
    found = 0; tried = 0
    for rc in itertools.product(*[range(t) for t in Uf]):
        if max(t // math.gcd(a, t) for a, t in zip(rc, Uf)) != eU: continue
        rho = [sum(a * u * eU // t for a, u, t in zip(rc, us, Uf)) % eU for us in Us]
        W = np.zeros((eU, q), np.int64)
        for j in range(oU): W[rho[j]] += Dm[j]
        Z = (W[:A] + W[A:]) // 2 * (1 if s > 0 else -1)
        tried += 1; hit = False
        for ci in range(A):
            for cv in range(q):
                Zt = np.roll(np.roll(Z, -ci, 0), -cv, 1)
                if tuple(Zt.flatten()) in S: hit = True
        found += hit
    print(name, 'search: orbits', K, 'nodes', nodes, 'solutions', len(sols), '; actual Z^1 found for', found, 'of', tried, 'top-order rho')
run('O130', 3, 3); run('O215', 3, 3)
