"""Independent DDS check (refuter): coset-slice enumeration + character test.
D subset G, 0 in D, |D|=k, DD^(-1) = k + l1(N-1) + l2(G-N)  <=>  for every character chi:
|chi(D)|^2 = k^2 (chi=1), k + l1(n-1) - l2 n (chi trivial on N, chi != 1), k - l1 (else).
Usage: python ind.py <m1,m2,...> <|N|> <k> <l1> <l2>   -> one line per N: count of D containing 0."""
import sys, itertools, ctypes
import numpy as np
try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)
except Exception:
    pass

shape = [int(x) for x in sys.argv[1].split(',')]
nord, k, l1, l2 = (int(x) for x in sys.argv[2:6])
els = list(itertools.product(*[range(m) for m in shape]))
idx = {e: i for i, e in enumerate(els)}
v = len(els)
def add(a, b): return tuple((x + y) % m for x, y, m in zip(a, b, shape))
def neg(a): return tuple((-x) % m for x, m in zip(a, shape))
zero = tuple(0 for _ in shape)

def closure(gens):
    S = {zero}; frontier = [zero]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = add(x, g)
            if y not in S:
                S.add(y); frontier.append(y)
                if len(S) > nord: return None
    return frozenset(S)
subs = set()
for gens in itertools.combinations_with_replacement(els, 3):
    S = closure(gens)
    if S is not None and len(S) == nord: subs.add(S)
subs = sorted(subs, key=lambda S: sorted(idx[x] for x in S))

# characters: chi_y(x) = exp(2 pi i sum x_j y_j / m_j)
L = 1
for m in shape: L = L * m // np.gcd(L, m)
E = np.array([[sum(x[j] * y[j] * (L // shape[j]) for j in range(len(shape))) % L for x in els] for y in els])
CH = np.exp(2j * np.pi * E / L)  # CH[y, x]

def exact_ok(D, N):
    cnt = [0] * v
    for a in D:
        for b in D:
            if a != b: cnt[idx[add(els[a], neg(els[b]))]] += 1
    return all(cnt[g] == (l1 if els[g] in N else l2) for g in range(v) if g != idx[zero])

for N in subs:
    n = len(N)
    Nidx = sorted(idx[x] for x in N)
    triv = np.array([all(abs(CH[y, x] - 1) < 1e-9 for x in Nidx) for y in range(v)])
    target = np.where(triv, k + l1 * (n - 1) - l2 * n, k - l1).astype(float)
    target[idx[zero]] = k * k
    # cosets, coset 0 = N
    seen = set(); cos = []
    for g in [zero] + els:
        if g in seen: continue
        c = sorted(idx[add(g, x)] for x in N); seen.update(els[i] for i in c); cos.append(c)
    m = len(cos)
    qchars = [y for y in range(v) if triv[y]]
    sizes = []
    for s in itertools.product(range(n + 1), repeat=m):
        if sum(s) != k or s[0] < 1: continue
        if all(abs(abs(sum(s[i] * CH[y, cos[i][0]] for i in range(m))) ** 2 - target[y]) < 1e-6 for y in qchars):
            sizes.append(s)
    z = idx[zero]
    def slices(i, s):
        if i == 0:
            rest = [x for x in cos[0] if x != z]
            return [(z,) + c for c in itertools.combinations(rest, s - 1)]
        return list(itertools.combinations(cos[i], s))
    count = 0; combos = 0
    half = (m + 1) // 2
    for s in sizes:
        left = [sum(t, ()) for t in itertools.product(*[slices(i, s[i]) for i in range(half)])]
        right = [sum(t, ()) for t in itertools.product(*[slices(i, s[i]) for i in range(half, m)])]
        if not right: right = [()]
        A = np.array([CH[:, list(D)].sum(axis=1) for D in left]) if left[0] else np.zeros((len(left), v))
        B = np.array([CH[:, list(D)].sum(axis=1) if D else np.zeros(v) for D in right])
        order = np.argsort(target)  # any order; first block filters
        first, restc = order[:8], order[8:]
        Bf, Br = B[:, first], B[:, restc]
        for ai, a in enumerate(A):
            combos += len(B)
            w = np.abs(Bf + a[first]) ** 2
            ok = np.all(np.abs(w - target[first]) < 1e-6, axis=1)
            cand = np.nonzero(ok)[0]
            if len(cand) == 0: continue
            w2 = np.abs(Br[cand] + a[restc]) ** 2
            ok2 = np.all(np.abs(w2 - target[restc]) < 1e-6, axis=1)
            for bi in cand[ok2]:
                D = left[ai] + right[bi]
                assert exact_ok(D, N), D
                count += 1
    split = any(x != zero and add(x, x) == zero and x not in {add(y, y) for y in els} for x in N)
    print(f"{shape} N={' '.join(str(i) for i in Nidx)} split={int(split)} sizes={sizes} count={count} combos={combos}", flush=True)
