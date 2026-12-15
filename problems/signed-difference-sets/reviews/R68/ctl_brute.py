"""Control: engine counts (up to translation, sum = +s) vs a direct brute force, on every in-class (k, lam) of small groups."""
import itertools, math, sys, time
import numpy as np
import sct
from check_rows import primes, selfconj, lcm

def brute_count(dims, k, lam, maxvec=6_000_000):
    v = math.prod(dims); s = math.isqrt(k + lam * (v - 1)); q = (k - s) // 2
    if (k - s) % 2 or q < 0: return 0
    if math.comb(v, k) * math.comb(k, q) > maxvec: return None
    pts = list(itertools.product(*[range(t) for t in dims]))
    T = np.array([[pts.index(tuple((a + b) % m for a, b, m in zip(x, g, dims))) for x in pts] for g in pts])
    signs = []
    for minus in itertools.combinations(range(k), q):
        sg = np.ones(k, dtype=np.int8); sg[list(minus)] = -1; signs.append(sg)
    signs = np.array(signs)
    cnt = 0; batch = []
    def flush(batch):
        if not batch: return 0
        B = np.concatenate(batch).astype(np.int16)
        ok = np.ones(len(B), dtype=bool)
        for gi in range(1, v):
            ok &= (B * B[:, T[gi]]).sum(axis=1) == lam
        return int(ok.sum())
    nb = 0
    for sup in itertools.combinations(range(v), k):
        M = np.zeros((len(signs), v), dtype=np.int8); M[:, list(sup)] = signs
        batch.append(M); nb += len(M)
        if nb > 200_000: cnt += flush(batch); batch = []; nb = 0
    cnt += flush(batch)
    assert cnt % v == 0
    return cnt // v

COUNTS = len(sys.argv) > 1 and sys.argv[1] == 'counts'
def rigid(rn): return lambda w: sct.rigid_list(w, rn)

if __name__ == "__main__":
    groups = [[4], [2, 2], [8], [2, 4], [2, 2, 2], [9], [3, 3], [16], [2, 8], [4, 4], [2, 2, 4], [2, 2, 2, 2], [12], [2, 6], [18], [3, 6]]
    tot = bad = 0
    for dims in groups:
        v = math.prod(dims); e = 1
        for t in dims: e = lcm(e, t)
        for k in range(1, v + 1):
            for lam in range(-k, k):
                n = k - lam; rn = math.isqrt(n); s2 = k + lam * (v - 1)
                if n <= 0 or rn * rn != n or s2 < 0 or math.isqrt(s2) ** 2 != s2: continue
                if not all(selfconj(p, e) for p in primes(n)): continue
                b = brute_count(dims, k, lam)
                if b is None: continue
                t0 = time.time()
                try:
                    sols, st = sct.run(dims, k, lam, rigid(rn), log=None, counts=COUNTS)
                    good = [D for D in sols if sct.is_sds(D, dims, k, lam)]
                    eng = len(good); extra = len(sols) - len(good)
                except RuntimeError as ex:
                    eng = 'CUT'; extra = 0
                tot += 1; flag = '' if (eng == b and extra == 0) else '  <-- MISMATCH'
                bad += bool(flag)
                print(dims, k, lam, 'brute', b, 'engine', eng, 'nonSDS', extra, f'{time.time()-t0:.1f}s' + flag, flush=True)
    print('cases', tot, 'mismatches', bad)
