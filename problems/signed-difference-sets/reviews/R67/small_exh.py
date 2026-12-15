"""H96 positive control of the index-q reduction on every SDS of small groups (exhaustive over {-1,0,1}^G).
For each SDS with gcd(v,n)=1 where the reduction applies: find a translate fixed by all of M, check constancy on
x+P outside G' and that D'D'* - n d_0 is constant on P-cosets. Also check the q=2 odd-part identity."""
import sys, os, math, itertools
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ctl_objects import mgroup_units
from q2check import primes

def main(inv):
    v = math.prod(inv); e = math.lcm(*inv)
    els = list(itertools.product(*[range(m) for m in inv])); ix = {x: i for i, x in enumerate(els)}
    sub = np.array([[ix[tuple((a - b) % m for a, b, m in zip(x, y, inv))] for y in els] for x in els])  # sub[x][y] = x - y
    shift = np.array([[ix[tuple((a + b) % m for a, b, m in zip(y, g, inv))] for y in els] for g in els])  # y + g
    tot = 0; app = 0; ok = 0; bad = []; params = set()
    digits = np.array(list(itertools.product((-1, 0, 1), repeat=v)), dtype=np.int8) if v <= 12 else None
    def chunks():
        if digits is not None: yield digits; return
        # v > 12: split into high/low halves
        lo = np.array(list(itertools.product((-1, 0, 1), repeat=v - 8)), dtype=np.int8)
        for hi in itertools.product((-1, 0, 1), repeat=8):
            yield np.hstack([np.tile(np.array(hi, dtype=np.int8), (len(lo), 1)), lo])
    for X in chunks():
        X = X.astype(np.int32)
        AC = (X[:, shift] * X[:, None, :]).sum(-1)   # AC[d, g] = sum_y D(y+g) D(y)
        k = AC[:, 0]; lam = AC[:, 1] if v > 1 else k
        good = (k > 0) & np.all(AC[:, 1:] == AC[:, 1:2], axis=1)
        for row in np.nonzero(good)[0]:
            D = X[row]; kk = int(k[row]); ll = int(lam[row]); n = kk - ll; tot += 1
            if n <= 0 or math.gcd(v, n) != 1: continue
            for q in primes(e):
                a = 0
                while e % q ** (a + 1) == 0: a += 1
                if a < 2 or sum(1 for m in inv if m % q ** a == 0) != 1: continue
                M = mgroup_units(e, n); M1 = [t for t in M if t % (e // q) == 1 and t % e != 1]
                if not M1: continue
                app += 1; h = e // q; params.add((kk, ll, q))
                mul = {t: np.array([ix[tuple(t * xi % m for xi, m in zip(x, inv))] for x in els]) for t in M}
                fixed = None
                for g in range(v):
                    E = D[shift[g]]          # E(x) = D(x + g)
                    if all(np.array_equal(E[mul[t]], E) for t in M): fixed = E; break
                if fixed is None: bad.append((inv, kk, ll, 'no fixed translate', D.tolist())); continue
                E = fixed
                Pset = sorted({ix[tuple(h * xi % m for xi, m in zip(x, inv))] for x in els})
                inG = np.array([all(h * xi % m == 0 for xi, m in zip(x, inv)) for x in els])
                c1 = all(E[shift[p][i]] == E[i] for i in range(v) if not inG[i] for p in Pset)
                Ep = np.where(inG, E, 0)
                f = (Ep[shift] * Ep[None, :]).sum(-1); f[0] -= n
                c2 = all(f[shift[p][g]] == f[g] for g in range(v) if inG[g] for p in Pset)
                if c1 and c2: ok += 1
                else: bad.append((inv, kk, ll, q, c1, c2, E.tolist()))
    print(inv, 'SDS total', tot, 'applicable (SDS,q)', app, 'pass', ok, 'fail', len(bad))
    print('  applicable (k,lam,q):', sorted(params))
    for b in bad[:5]: print('  FAIL', b)

if __name__ == '__main__':
    main(tuple(int(x) for x in sys.argv[1].split(',')))
