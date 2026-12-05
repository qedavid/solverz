"""Controls for Rule E on every stored set (independent loader). For each object: verify it is an SDS; if 4 | n and
2 is self-conjugate mod exp V, test every surjection U -> Z2^2: is evenness forced by the F2 code (e1code), and is
the object's contraction to Z2^2 x V even? Rigid-shape objects: is Y/2 = b H + eps m [h]?"""
import os, re, sys, math, itertools, collections
import numpy as np
from e1code import code_basis
WT = sys.argv[1]
HDR = re.compile(r"^(C\d+(?:xC\d+)*)\s*\((\d+),(\d+),(-?\d+)\)")
def selfconj(p, w):
    w0 = w
    while w0 % p == 0: w0 //= p
    if w0 <= 2: return True
    x = p % w0
    for _ in range(w0 + 1):
        if x == w0 - 1: return True
        x = x * p % w0
    return False
def load(fn):
    L = [l.split() for l in open(fn, encoding="utf-8") if l.strip()]
    m = HDR.match(" ".join(L[0])); mods = [int(x[1:]) for x in m[1].split("x")]
    D = {tuple(int(x) % mods[i] for i, x in enumerate(t[:-1])): (1 if t[-1] == "+" else -1) for t in L[1:]}
    return mods, (int(m[2]), int(m[3]), int(m[4])), D
def is_sds(mods, par, D):
    v, k, lam = par
    A = np.zeros(mods, dtype=np.int64)
    for g, e in D.items(): A[g] = e
    F = np.fft.fftn(A); ac = np.real(np.fft.ifftn(F * np.conj(F))).round().astype(np.int64)
    ac0 = ac.flat[0]; ac.flat[0] = lam
    return len(D) == k and ac0 == k and (ac == lam).all()
code_cache = {}
res = collections.Counter(); bad = []; rigid_rep = []
for fn in sorted(os.listdir(WT + "/objects"), key=lambda s: int(s[1:-4]) if s[1:-4].isdigit() else 0):
    if not re.match(r"O\d+\.txt$", fn): continue
    mods, par, D = load(WT + "/objects/" + fn); v, k, lam = par; n = k - lam
    if math.prod(mods) != v: res["bad header"] += 1; continue
    two = [m & -m for m in mods]; odd = [m // t for m, t in zip(mods, two)]
    w = 1
    for o in odd: w = math.lcm(w, o)
    st = sorted(two)
    if n % 4 or len(st) < 2 or st[-1] < 8 or st[-2] < 4 or not selfconj(2, w): continue
    if not is_sds(mods, par, D): res["NOT AN SDS"] += 1; bad.append((fn, "not sds")); continue
    Umods = tuple(t for t in two if t > 1); Uidx = [i for i, t in enumerate(two) if t > 1]
    if Umods not in code_cache: code_cache[Umods] = code_basis(list(Umods))
    els, basis = code_cache[Umods]
    r = len(Umods)
    # surjections U -> Z2^2: pairs of independent functionals on U/2U (F2^r), one per 2-dim subspace (ordered basis fine)
    funcs = [f for f in itertools.product((0, 1), repeat=r) if any(f)]
    seen = set(); forced_any = False; ontoZ4Z8 = st[-1] >= 8 and st[-2] >= 4
    for f1, f2 in itertools.combinations(funcs, 2):
        f3 = tuple(a ^ b for a, b in zip(f1, f2)); sub = frozenset((f1, f2, f3))
        if sub in seen: continue
        seen.add(sub)
        def phi(u): return (sum(a * x for a, x in zip(f1, u)) % 2, sum(a * x for a, x in zip(f2, u)) % 2)
        masks = collections.defaultdict(int)
        for i, g in enumerate(els): masks[phi(g)] |= 1 << i
        forced = all((vec & mk).bit_count() % 2 == 0 for vec in basis for mk in masks.values())
        Y = collections.Counter()
        for g, e in D.items():
            u = tuple(g[i] % two[i] for i in Uidx); x = tuple(g[i] % odd[i] for i in range(len(mods)))
            Y[phi(u) + x] += e
        even = all(y % 2 == 0 for y in Y.values())
        res[("forced" if forced else "free", "even" if even else "odd")] += 1
        if forced: forced_any = True
        if forced and not even: bad.append((fn, mods, par, (f1, f2)))
        m = math.isqrt(n // 4)
        if forced and m * m * 4 == n and m % 2 == 1:
            nV = math.prod(odd); Hn = 4 * nV; c = (v // Hn)
            Z = {}
            for key in itertools.product((0, 1), (0, 1), *[range(o) for o in odd]): Z[key] = Y.get(key, 0) // 2
            vals = collections.Counter(Z.values())
            rig = len(vals) == 2 and abs(max(vals) - min(vals)) == m and 1 in vals.values() or (len(vals) == 1)
            rigid_rep.append((fn, mods, par, "m=%d" % m, dict(vals), "rigid form" if rig else "NOT rigid form"))
    res[("in scope U->>Z4xZ8" if ontoZ4Z8 else "U not onto Z4xZ8", "some forced" if forced_any else "none forced")] += 1
for x in sorted(res.items(), key=str): print(x)
print("violations (forced but odd, or not an SDS):", bad)
for x in rigid_rep: print(x)
