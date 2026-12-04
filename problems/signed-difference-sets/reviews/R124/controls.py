"""No false kill: every known set (objects/, Johnson sets.json as data), every Ma quotient H = Z_{p^j} x K (every p with
p^2 | n, every cyclic factor carrying the p-part, every level j, every self-conjugate product K of cyclic quotients),
every b with p^(2b) | n.  Check the set's own (zeta, E) against the conditions with the refuter code, and in the
regime j = 1, c < p^b, nprime > 1 also run the full engine (must say FOUND).  Usage: python controls.py ROOT [regime-only]"""
import lowprio, sys, os, re, glob, json, math, itertools
import numpy as np
import engine as eng

ROOT = sys.argv[1]
REGIME_ONLY = len(sys.argv) > 2


def vp(x, p):
    e = 0
    while x % p == 0:
        x //= p
        e += 1
    return e


def pfactors(x):
    out, d = [], 2
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1
    return out + ([x] if x > 1 else [])


def selfconj(p, m):
    return m == 1 or any(pow(p, i, m) == m - 1 for i in range(1, 2 * m + 1))


def load():
    sets = []
    for f in sorted(glob.glob(os.path.join(ROOT, "objects", "O*.txt"))):
        lines = open(f, encoding="utf-8").read().split("\n")
        mm = re.match(r"(\S+)\s+\((\d+),\s*(\d+),\s*(-?\d+)\)", lines[0])
        if not mm:
            continue
        shape = [int(x[1:]) for x in mm.group(1).split("x")]
        D = {}
        for ln in lines[1:]:
            t = ln.split()
            if t:
                D[tuple(int(x) for x in t[:-1])] = 1 if t[-1] == "+" else -1
        sets.append((os.path.basename(f), int(mm.group(2)), int(mm.group(3)), int(mm.group(4)), shape, D))
    jf = os.path.join(ROOT, "scratch", "johnson", "raw", "data", "sds-2026-11-v1.1", "sets.json")
    for key, rec in json.load(open(jf, encoding="utf-8"))["sets"].items():
        mm = re.fullmatch(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", key)
        D = {tuple(x): 1 for x in rec["P"]}
        D.update({tuple(x): -1 for x in rec["N"]})
        sets.append(("J:" + key, int(mm.group(1)), int(mm.group(2)), int(mm.group(3)),
                     [int(x) for x in mm.group(4).split(",")], D))
    return sets


def verify(v, k, lam, shape, D):
    if len(D) != k or math.prod(shape) != v:
        return False
    arr = np.zeros(shape, dtype=np.int64)
    for x, sg in D.items():
        arr[x] = sg
    F = np.fft.fftn(arr)
    C = np.rint(np.fft.ifftn(np.abs(F) ** 2).real).astype(np.int64).ravel()
    return C[0] == k and bool(np.all(C[1:] == lam))


def ma_quotients(shape, p):
    odd = [m // p ** vp(m, p) for m in shape]
    divs = [[d for d in range(1, o + 1) if o % d == 0] for o in odd]
    for si, m in enumerate(shape):
        for j in range(1, vp(m, p) + 1):
            for d in itertools.product(*divs):
                if selfconj(p, math.lcm(*d)):
                    yield si, j, d


stats = dict(sets=0, bad_sets=0, pairs=0, viol=0, regime=0, regime_found=0, regime_cut=0)
for name, v, k, lam, shape, D in load():
    if not verify(v, k, lam, shape, D):
        stats["bad_sets"] += 1
        continue
    stats["sets"] += 1
    n = k - lam
    s = sum(D.values())
    for p in pfactors(v):
        if n == 0 or n % (p * p):
            continue
        for si, j, d in ma_quotients(shape, p):
            ks = tuple(x for x in d if x > 1)
            for b in range(1, vp(n, p) // 2 + 1):
                cc = v // (p ** j * math.prod(ks))
                regime = j == 1 and cc < p ** b and n // p ** (2 * b) > 1
                if REGIME_ONLY and not regime:
                    continue
                P = eng.setup(v, k, lam, p, j, ks, b)
                H = P["H"]
                Y = np.zeros(H.N, dtype=np.int64)
                for x, sg in D.items():
                    key = (x[si] % P["q"],) + tuple(x[i] % d[i] for i in range(len(shape)) if d[i] > 1)
                    Y[H.idx[key]] += sg
                if s < 0:
                    Y = -Y
                stats["pairs"] += 1
                hidx = eng.coset_index(P)
                Yc = Y[hidx]
                a = Yc.min(axis=1)
                ok = bool(np.all((Yc - a[:, None]) % p ** b == 0))
                E = np.zeros(H.N, dtype=np.int64)
                for hb in range(P["Hb"].N):
                    E[hidx[hb]] = (Yc[hb] - a[hb]) // p ** b
                ok = ok and int(E.max()) <= P["m"] and eng.e1_exact(P, E) and eng.c3_ok(P, Y) and eng.m_ok(P, Y)
                Z = Yc.sum(axis=1)
                ok = ok and bool(np.all(Z % p == 0))
                zeta = Z // p
                C = P["Hb"].corr(zeta)
                ok = ok and p * zeta.sum() == abs(s) and p * p * C[0] == n + lam * p * P["c"] and \
                    bool(np.all(p * p * C[1:] == lam * p * P["c"]))
                if not ok:
                    stats["viol"] += 1
                    print("VIOLATION", name, p, si, j, d, b, flush=True)
                if regime:
                    stats["regime"] += 1
                    w = E[hidx]
                    wsum = int(sum(p * int((r * r).sum()) - int(r.sum()) ** 2 for r in w))
                    if wsum != (p - 1) * P["np_"]:
                        print("WEIGHT-MISMATCH", name, wsum, flush=True)
                    if math.comb(P["Hb"].N - 1, min(P["np_"], P["Hb"].N) - 1) > 3000:
                        stats["regime_cut"] += 1
                        print("regime-own-only", name, (v, k, lam), p, ks, "c", P["c"], "b", b, "nprime", P["np_"], flush=True)
                        continue
                    try:
                        info = eng.decide(v, k, lam, p, 1, ks, b, root_cap=1_000_000)[0]
                        if info["verdict"] == "FOUND":
                            stats["regime_found"] += 1
                        else:
                            print("REGIME-NOT-FOUND", name, p, ks, b, info, flush=True)
                    except RuntimeError:
                        stats["regime_cut"] += 1
                    print("regime", name, (v, k, lam), p, ks, "c", P["c"], "b", b, "nprime", P["np_"], flush=True)
print(stats, flush=True)
