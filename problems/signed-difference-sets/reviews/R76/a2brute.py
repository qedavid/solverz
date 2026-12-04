"""Direct test of A2 (exploration): on G = U x V, h in 2^(j-1)U of order 2, every integer f with |psi(f)|^2 = n for all
characters psi with psi(h) = -1 has f(x) = f(x+h) mod 2. psi(f) = sum over a transversal T of <h> of g = f - f(.+h);
Parseval forces sum_T g^2 = n. Enumerate all integer g on T with sum g^2 = n and |entries| <= B; count those with an odd
entry that meet every character condition (A2 violations) and the even ones (solutions that respect A2)."""
import itertools
import numpy as np
def vecs(N, n, B):
    out = []
    def rec(pre, rem):
        if len(pre) == N:
            if rem == 0: out.append(pre)
            return
        if rem > (N - len(pre)) * B * B: return
        for x in range(-B, B + 1):
            if x * x <= rem: rec(pre + [x], rem - x * x)
    rec([], n)
    return np.array(out, dtype=np.int64)
def run(Ufac, Vfac, hU, n, B, label):
    shape = tuple(Ufac) + tuple(Vfac)
    pts = list(itertools.product(*[range(m) for m in shape]))
    h = tuple(hU) + (0,) * len(Vfac)
    add = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, shape))
    T, seen = [], set()
    for x in pts:
        if x in seen: continue
        T.append(x); seen.add(x); seen.add(add(x, h))
    ph = lambda c, x: np.exp(2j * np.pi * sum(ci * xi / m for ci, xi, m in zip(c, x, shape)))
    chars = [c for c in pts if abs(ph(c, h) + 1) < 1e-9]
    M = np.array([[ph(c, x) for x in T] for c in chars])
    G = vecs(len(T), n, B)
    bad = even = 0
    for i in range(0, len(G), 200000):
        blk = G[i:i + 200000]
        F = blk @ M.T
        ok = np.all(np.abs(np.abs(F) ** 2 - n) < 1e-6, axis=1)
        odd = np.any(blk % 2 != 0, axis=1)
        bad += int((ok & odd).sum()); even += int((ok & ~odd).sum())
    print(f'{label}: n={n} |T|={len(T)} B={B} vectors={len(G)} A2-violations={bad} even-solutions={even}', flush=True)
if __name__ == '__main__':
    run([2, 2], [3], [1, 0], 16, 4, 'edge Z2xZ2 x Z3')
    run([2, 2], [3], [1, 0], 48, 7, 'edge Z2xZ2 x Z3')
    run([2, 2], [3], [1, 0], 144, 12, 'edge Z2xZ2 x Z3')
    run([2, 2], [5], [1, 0], 80, 9, 'edge Z2xZ2 x Z5')
    run([4, 2], [], [2, 0], 144, 12, 'edge Z4xZ2')
    run([4, 2], [], [2, 0], 80, 9, 'edge Z4xZ2')
    run([2, 4], [], [0, 2], 400, 20, 'edge Z2xZ4')
    run([2, 2, 2], [], [1, 0, 0], 16, 4, 'BELOW edge Z2^3 (control)')
    run([2, 2, 2], [], [1, 0, 0], 144, 12, 'BELOW edge Z2^3 (control)')
    run([2], [7], [1], 4, 2, 'Z2 x Z7, 2 not s.c. (control)')
    run([2], [7], [1], 36, 6, 'Z2 x Z7, 2 not s.c. (control)')
