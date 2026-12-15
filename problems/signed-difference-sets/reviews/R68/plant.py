"""Control (3): every known set in the class (objects/ and transfer C's sets.tsv) must (a) be an SDS (exact),
(b) have chi(D) = rn * root of unity for every nontrivial chi (numerical, tolerance 1e-6), (c) be found by sct:
the canonical form of its image on every level of the chain is among the engine's nodes (run with keep=True)."""
import sys, os, re, json, math, glob, itertools, time
import numpy as np, sct
from rowlib import load, in_class
OBJ = r"problems/signed-difference-sets/objects"
TC = r"problems/signed-difference-sets/scratch/ideator/2026-11-15-transfer-c/sets.tsv"
def inv_factors(fs):
    # elementary divisors -> invariant factors (ascending, each divides the next)
    pp = {}
    for m in fs:
        x, p = m, 2
        while x > 1:
            e = 0
            while x % p == 0: x //= p; e += 1
            if e: pp.setdefault(p, []).append(p ** e)
            p += 1
    r = max(len(l) for l in pp.values()) if pp else 0
    out = [1] * r
    for p, l in pp.items():
        l = sorted(l, reverse=True)
        for i, q in enumerate(l): out[r - 1 - i] *= q
    return out
def objects():
    for f in sorted(glob.glob(OBJ + "/O*.txt")):
        L = open(f).read().split('\n'); hd = L[0].split()
        fs = [int(t) for t in hd[0].replace('C', ' ').replace('x', ' ').split()]
        v, k, lam = map(int, hd[1].strip('()').split(','))
        D = np.zeros(fs, dtype=np.int64)
        for ln in L[1:]:
            t = ln.split()
            if not t: continue
            D[tuple(int(a) for a in t[:-1])] = 1 if t[-1] == '+' else -1
        yield os.path.basename(f), fs, v, k, lam, D
def to_inv(fs, D):
    """re-coordinatise D from the factor list fs to the invariant-factor group by CRT on prime-power parts (only
    needed when fs is not already in invariant-factor form)."""
    g = inv_factors(fs)
    if list(fs) == g: return g, D.reshape(-1)
    return None, None
def rigid_ok(D, dims, rn):
    F = np.fft.fftn(D.reshape(dims).astype(float))
    w = 1
    for t in dims: w = w * t // math.gcd(w, t)
    W = 2 * w
    for idx in itertools.product(*[range(t) for t in dims]):
        if not any(idx): continue
        z = F[idx] / rn
        if abs(abs(z) - 1) > 1e-6: return False
        if abs(z ** W - 1) > 1e-6: return False
    return True
def project(D, dims, e):
    P = sct.points(dims); Y = np.zeros(math.prod(e), dtype=np.int64)
    np.add.at(Y, sct.index_of(P, e), D.reshape(-1)); return Y
if __name__ == "__main__":
    COUNTS = len(sys.argv) > 3 and sys.argv[3] == 'counts'
    tl = float(sys.argv[1]); maxv = int(sys.argv[2]) if len(sys.argv) > 2 else 64
    items = []
    for name, fs, v, k, lam, D in objects():
        g, Dv = to_inv(fs, D)
        items.append((name, g, v, k, lam, Dv, fs))
    for ln in open(TC).read().split('\n')[1:]:
        if not ln.strip(): continue
        rid, key, vec = ln.split('\t')
        m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', key)
        items.append((rid, [int(t) for t in m[4].split(',')], int(m[1]), int(m[2]), int(m[3]), np.array(json.loads(vec)), None))
    for name, g, v, k, lam, Dv, fs in items:
        if g is None: print(name, fs, 'SKIP not in invariant-factor coordinates', flush=True); continue
        n = k - lam; x = dict(v=v, k=k, l=lam, g=tuple(g))
        if not in_class(x) or v > maxv: continue
        rn = math.isqrt(n); s = math.isqrt(k + lam * (v - 1))
        ok_sds = sct.is_sds(Dv, g, k, lam)
        if int(Dv.sum()) < 0: Dv = -Dv
        ok_rig = rigid_ok(Dv, g, rn)
        t0 = time.time()
        try:
            ch = [(0, 3), (1, 3), (1, 3), (1, 2)] if list(g) == [3, 18] else None
            sols, st, levels = sct.run(g, k, lam, lambda w: sct.rigid_list(w, rn), chain=ch, tlimit=tl, log=None, keep=True, counts=COUNTS)
            miss = []
            for e, nodes in levels:
                P = sct.points(e); T = np.array([sct.index_of(P + P[t][None, :], e) for t in range(len(P))])
                if sct.canon(project(Dv, g, e), T) not in nodes: miss.append('x'.join(map(str, e)))
            res = 'PLANT-OK' if not miss and len(levels) and levels[-1][0] == list(g) else f'MISSED at {miss}'
            res += f' sols={len(sols)}'
        except RuntimeError as ex:
            res = 'CUT ' + repr(ex); miss = []
            for e, nodes in getattr(ex, 'levels', []):
                P = sct.points(e); T = np.array([sct.index_of(P + P[t][None, :], e) for t in range(len(P))])
                if sct.canon(project(Dv, g, e), T) not in nodes: miss.append('x'.join(map(str, e)))
            res += f' levels-done={len(getattr(ex, "levels", []))} missed={miss}'
        print(name, g, (v, k, lam), 'sds', ok_sds, 'rigid', ok_rig, res, f'{time.time()-t0:.1f}s', flush=True)
