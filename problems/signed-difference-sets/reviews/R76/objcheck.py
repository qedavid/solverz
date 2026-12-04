"""A2/A3/E1/A5 on every stored object (exploration). For each object at Ma's edge (any 2-rank, a = floor(v2(n)/2) >= 1,
2 s.c. mod exp V, exp U = 2^(u-a+1)) check D(x) = D(x+h) mod 2 for EVERY h in 2^(j-1)U \ 0, E0, E1, the split sizes;
also report objects one step off the edge for contrast."""
import os, re, math, itertools
import numpy as np
OBJ = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/objects'
def v2(x):
    e = 0
    while x % 2 == 0: x //= 2; e += 1
    return e
def sc2(w):
    if w <= 2: return True
    seen = set(); y = 1
    while y not in seen:
        seen.add(y)
        if y == w - 1: return True
        y = 2 * y % w
    return False
def load(p):
    L = open(p).read().split('\n')
    m = re.match(r'(\S+)\s*\((\d+),\s*(\d+),\s*(-?\d+)\)', L[0])
    if not m: return None
    shape = tuple(int(x) for x in re.findall(r'C(\d+)', m.group(1)))
    D = np.zeros(shape, dtype=np.int64)
    for ln in L[1:]:
        f = ln.split()
        if len(f) < 2: continue
        D[tuple(int(x) for x in f[:-1])] = 1 if f[-1] == '+' else -1
    return shape, D, int(m.group(2)), int(m.group(3)), int(m.group(4))
cnt = {'edge': 0, 'edge_ok': 0, 'invalid': 0, 'below_fail': 0, 'below': 0}
for fn in sorted(os.listdir(OBJ), key=lambda s: (len(s), s)):
    if not fn.startswith('O'): continue
    r = load(os.path.join(OBJ, fn))
    if r is None: print('skip', fn); continue
    shape, D, v, k, lam = r
    F = np.fft.fftn(D); A = np.rint(np.real(np.fft.ifftn(F * np.conj(F)))).astype(np.int64).ravel()
    if A[0] != k or any(A[1:] != lam) or D.size != v: cnt['invalid'] += 1; continue
    n = k - lam
    if n <= 0 or v2(n) < 2: continue
    a = v2(n) // 2
    # Sylow 2 structure from the cyclic factors
    U = sorted([2 ** v2(g) for g in shape if g % 2 == 0], reverse=True)
    if not U: continue
    u = sum(v2(q) for q in U); j = v2(U[0])
    expV = math.lcm(*[g >> v2(g) for g in shape])
    if not sc2(expV): continue
    # elements h in 2^(j-1)U: per axis, component a multiple of g/2 where the axis 2-part is 2^j
    axes = [ax for ax, g in enumerate(shape) if g % 2 == 0 and v2(g) == j]
    hs = []
    for t in itertools.product([0, 1], repeat=len(axes)):
        if not any(t): continue
        h = [0] * len(shape)
        for ax, ti in zip(axes, t): h[ax] = ti * shape[ax] // 2
        hs.append(tuple(h))
    cong = all(np.all((D - np.roll(D, tuple(-x for x in h), axis=tuple(range(len(shape))))) % 2 == 0) for h in hs)
    s = int(D.sum())
    tag = 'edge' if j == u - a + 1 else ('below' if j < u - a + 1 else 'above')
    if tag == 'edge':
        cnt['edge'] += 1
        e0 = lam % 2 == 0 and (k + lam) % 4 == 0; e1 = 2 * abs(s) <= k + lam
        ok = cong and e0 and e1
        cnt['edge_ok'] += ok
        print(fn, shape, (v, k, lam), 'rank', len(U), 'a', a, 'n', n, 'cong', cong, 'E0', e0, 'E1', e1, 'nh', len(hs))
    elif tag == 'below':
        cnt['below'] += 1; cnt['below_fail'] += (not cong)
    else:
        print('ABOVE EDGE (C21 says impossible):', fn, shape, (v, k, lam))
print(cnt)
