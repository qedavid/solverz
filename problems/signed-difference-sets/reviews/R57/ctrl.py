"""Controls from known sets (objects/): verify each set is an SDS, contract it to every componentwise quotient H
(h <= HMAX, 1 < h < v), every odd prime q | n with gcd(q, h) = 1; write member lines (ctrl_member.txt) and
search tasks (ctrl_tasks.txt; a vector exists, so the search must not say NONE). Usage: python ctrl.py <objects dir>"""
import math, os, sys, itertools
import numpy as np
HMAX = 81
OBJ = sys.argv[1]
def primes(n):
    out, p = [], 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    return out + ([n] if n > 1 else [])
mem, tasks, bad, nsets = open("ctrl_member.txt", "w"), open("ctrl_tasks.txt", "w"), [], 0
seen = set()
for fn in sorted(os.listdir(OBJ)):
    if not fn.endswith(".txt"): continue
    lines = [l.split() for l in open(os.path.join(OBJ, fn)) if l.strip()]
    g, par = lines[0][0], lines[0][1]
    shape = [int(x.lstrip("C")) for x in g.split("x")]
    v, k, lam = [int(x) for x in par.strip("()").split(",")]
    D = np.zeros(shape, dtype=np.int64)
    for l in lines[1:]:
        D[tuple(int(x) for x in l[:-1])] = 1 if l[-1] == "+" else -1
    if math.prod(shape) != v or int(np.abs(D).sum()) != k: bad.append(f"{fn}: v/k mismatch"); continue
    # autocorrelation via FFT (exact after rounding; values small)
    F = np.fft.fftn(D)
    ac = np.rint(np.real(np.fft.ifftn(F * np.conj(F)))).astype(np.int64)
    exp = np.full(shape, lam); exp[(0,) * len(shape)] = k
    if not (ac == exp).all(): bad.append(f"{fn}: not an SDS"); continue
    nsets += 1
    n = k - lam
    qs = [q for q in primes(n) if q > 2] if n > 0 else []
    for d in itertools.product(*[[x for x in range(1, m + 1) if m % x == 0] for m in shape]):
        h = math.prod(d)
        if not (1 < h < v and h <= HMAX): continue
        Y = np.zeros(d, dtype=np.int64)
        for idx, val in np.ndenumerate(D):
            if val: Y[tuple(i % di for i, di in zip(idx, d))] += val
        y = Y.reshape(-1)
        c = v // h
        tot = n + lam * v
        s = math.isqrt(tot)
        for q in qs:
            if math.gcd(q, h) != 1: continue
            key = (v, k, lam, tuple(d), q, tuple(y))
            if key in seen: continue
            seen.add(key)
            ds = ",".join(map(str, d))
            mem.write(f"{ds} {q} {int(y.sum())} {','.join(map(str, y))} {fn} v={v} k={k} lam={lam}\n")
            tasks.write(f"{fn[:-4]} {v} {k} {lam} {q} {c} {s} {k + lam * (c - 1)} {lam * c} {h} {ds} ctrl pinned={q > 2 * c}\n")
print(nsets, "sets verified;", len(seen), "(set, H, q) controls;", len(bad), "bad:", bad[:10])
