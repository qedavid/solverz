"""Independent check of Angle A (A1 identity, A2 complement bound) and B1 (fixed-fibre congruence)
on every stored object. For every prime p | n with p not dividing v, E = v_p(n), P = p^E, N = n/P:
R = (D^(p) D^(-1) - lam G)/P must be integral with sum N and R R^(-1) = N^2; if v - 2s + lam < P
(s > 0 after negation) R must be N[g]. When R = N[g], a translate D' with D'(px) = D'(x) is found
and B1 is checked: for G = U x V (U = Sylow-2), every real character t of U has
X_t(0) = t(A) mod f and X_t(0) = wt(D'_0) mod 2, f = gcd of ord_q(p) over primes q | |V|."""
import os, re, sys, math, itertools
import numpy as np
OBJ = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "objects")

def primes_of(x):
    out, q = [], 2
    while q * q <= x:
        if x % q == 0:
            out.append(q)
            while x % q == 0: x //= q
        q += 1
    if x > 1: out.append(x)
    return out

def ordmod(a, q):
    o, y = 1, a % q
    while y != 1:
        y = y * a % q; o += 1
    return o

def load(fn):
    with open(os.path.join(OBJ, fn)) as f:
        head = f.readline()
        mt = re.match(r"\s*(\S+)\s*\((-?\d+),(-?\d+),(-?\d+)\)", head)
        facs = tuple(int(x) for x in mt.group(1).replace("C", "").split("x"))
        v, k, lam = int(mt.group(2)), int(mt.group(3)), int(mt.group(4))
        A = np.zeros(facs, dtype=np.int64)
        for line in f:
            p = line.split()
            if not p: continue
            A[tuple(int(x) for x in p[:-1])] += 1 if p[-1] == "+" else -1
    return facs, v, k, lam, A

def corr(A, B):
    return np.rint(np.real(np.fft.ifftn(np.fft.fftn(A) * np.conj(np.fft.fftn(B))))).astype(np.int64)

def pmap(A, p):
    idx = np.indices(A.shape)
    B = np.zeros_like(A)
    tgt = tuple((p * idx[i]) % A.shape[i] for i in range(A.ndim))
    np.add.at(B, tgt, A)
    return B

def shift(A, t):
    return np.roll(A, tuple(-x for x in t), axis=tuple(range(A.ndim)))  # D'(x) = D(x + t)

stats = dict(objs=0, tests=0, a2dom=0, mult=0, b1=0)
bad = []
for fn in sorted(os.listdir(OBJ), key=lambda s: int(re.sub(r"\D", "", s) or 0)):
    if not fn.endswith(".txt"): continue
    facs, v, k, lam, A = load(fn)
    assert A.size == v and np.abs(A).sum() == k and set(np.unique(A)) <= {-1, 0, 1}, fn
    ac = corr(A, A); z = (0,) * A.ndim
    assert ac[z] == k and (np.delete(ac.ravel(), 0) == lam).all(), fn + " not SDS"
    stats["objs"] += 1
    s = int(A.sum())
    if s < 0: A = -A; s = -s
    n = k - lam
    if n <= 0: continue
    for p in primes_of(n):
        if v % p == 0: continue
        E = 0; t = n
        while t % p == 0: t //= p; E += 1
        P, N = p ** E, n // p ** E
        F = corr(pmap(A, p), A) - lam
        stats["tests"] += 1
        if (F % P != 0).any(): bad.append((fn, p, "not integral")); continue
        R = F // P
        rr = corr(R, R)
        if R.sum() != N or rr[z] != N * N or (np.delete(rr.ravel(), 0) != 0).any():
            bad.append((fn, p, "sum/norm", int(R.sum()))); continue
        lamc = v - 2 * s + lam
        assert lamc >= 0
        isN = (np.count_nonzero(R) == 1 and R.max() == N)
        if s > 0 and lamc < P:
            stats["a2dom"] += 1
            print("A2 domain:", fn, facs, (v, k, lam), "p", p, "lam'", lamc, "P", P, "R=N[g]:", isN)
            if not isN: bad.append((fn, p, "A2 violated"))
        if not isN: continue
        stats["mult"] += 1
        # translate fixed by p
        found = None
        for t in itertools.product(*[range(f) for f in facs]):
            Dt = shift(A, t)
            if (pmap(Dt, p) == Dt).all(): found = Dt; break
        if found is None: bad.append((fn, p, "no fixed translate")); continue
        # B1 on U x V
        two = [1 << (f & -f).bit_length() - 1 for f in facs]
        odd = [f // t2 for f, t2 in zip(facs, two)]
        oV = math.prod(odd)
        if oV == 1 or math.prod(two) == 1: continue
        qs = primes_of(oV); fgcd = 0
        for q in qs: fgcd = math.gcd(fgcd, ordmod(p, q))
        # fibre over V = 0: coordinates i with i % odd == 0
        sl = tuple(slice(None, None, o) for o in odd)  # i = o*j, j in range(two): i mod odd == 0
        fib = found[sl]                     # indexed by j; U-coordinate = (o*j) mod two
        Acon = np.zeros(two, dtype=np.int64)  # contraction to U
        idx = np.indices(found.shape)
        np.add.at(Acon, tuple(idx[i] % two[i] for i in range(found.ndim)), found)
        ufib = np.zeros(two, dtype=np.int64)
        jdx = np.indices(fib.shape)
        np.add.at(ufib, tuple((odd[i] * jdx[i]) % two[i] for i in range(fib.ndim)), fib)
        wt = int(np.abs(ufib).sum())
        uidx = np.indices(tuple(two))
        okall = True
        for eps in itertools.product((0, 1), repeat=len(two)):
            if any(e and t2 == 1 for e, t2 in zip(eps, two)): continue
            sg = (-1) ** sum(e * uidx[i] for i, e in enumerate(eps))
            X0 = int((ufib * sg).sum()); tA = int((Acon * sg).sum())
            ok = (X0 - tA) % fgcd == 0 and (X0 - wt) % 2 == 0
            okall &= ok
        stats["b1"] += 1
        if not okall: bad.append((fn, p, "B1 violated"))
print(stats)
print("violations:", bad)
