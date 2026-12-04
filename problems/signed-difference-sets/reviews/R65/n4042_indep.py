"""H93: independent search for N4042 = SDS(133,121,44) on Z_133, given (hand-checked) that some translate is fixed by x -> 11x
and, WLOG s = +77 (D -> -D), D = G - Z - 2M with Z a (133,12,1) planar DS (mod-2 argument) and M of size 22, so
0 in M and M = {0} + 7 orbits, condition 2MM* + ZM* + MZ* = 11 off 0 (my own expansion; every term >= 0 -> prune).
Own code: orbits, planar Z by full enumeration, unit-group orbit of the Z's, DFS vectorised over candidates,
leaf re-check by the full autocorrelation of D. Validation: planted targets must be found."""
import itertools, numpy as np, sys, random, time
v, t = 133, 11
orb = []; seen = set()
for x in range(v):
    if x in seen: continue
    o = []; y = x
    while y not in seen: seen.add(y); o.append(y); y = y * t % v
    orb.append(sorted(o))
assert len(orb) == 45 and orb[0] == [0]
R = len(orb)
ind = np.zeros((R, v), dtype=np.int64)
for i, o in enumerate(orb): ind[i, o] = 1
F = np.fft.fft(ind, axis=1)
# C[i, j, g] = #{x in O_i, y in O_j : x - y = g}
C = np.rint(np.fft.ifft(F[:, None, :] * np.conj(F[None, :, :]), axis=2).real).astype(np.int64)
# planar Z: all 4-subsets of nonzero orbits (0 cannot be in Z: |Z| = 12 = 0 mod 3)
Zs = []
for comb in itertools.combinations(range(1, R), 4):
    cnt = sum(C[i, j] for i in comb for j in comb)
    if cnt[0] == 12 and (cnt[1:] == 1).all(): Zs.append(comb)
print('planar 11-invariant Z:', len(Zs))
# unit-group orbit of the planar Z's (justifies searching one Z; all are run anyway)
Zsets = {frozenset(x for i in z for x in orb[i]): z for z in Zs}
z0 = next(iter(Zsets)); units = [u for u in range(1, v) if np.gcd(u, v) == 1]
images = {frozenset(u * x % v for x in z0) for u in units}
print('units', len(units), 'images of one Z that are 11-invariant planar:', len(images & set(Zsets)), 'distinct images', len(images))
def search(Z, target, Mfixed0=True, cap=None):
    """All M = {0} + 7 orbits (disjoint from Z) with 2MM* + ZM* + MZ* == target off 0 (prune: <= target)."""
    cand = [i for i in range(1, R) if i not in Z]
    ZC = sum(C[z, :] + C[:, z] for z in Z)                       # ZC[i] = (O_i Z* + Z O_i*)
    inc0 = 2 * C[np.arange(R), np.arange(R)] + ZC                 # self part of each orbit
    sols = []; nodes = [0]
    def dfs(pos, chosen, W, S):
        nodes[0] += 1
        if len(chosen) == 8:
            if (W[1:] == target[1:]).all(): sols.append(tuple(chosen))
            return
        need = 8 - len(chosen)
        ids = cand[pos:]
        if len(ids) < need: return
        inc = inc0[ids] + 2 * S[ids]                               # increment if orbit i is added
        ok = ((W[None, 1:] + inc[:, 1:]) <= target[None, 1:]).all(axis=1)
        for q, i in enumerate(ids):
            if not ok[q]: continue
            dfs(pos + q + 1, chosen + [i], W + inc[q], S + C[:, i] + C[i, :])
    S0 = C[:, 0] + C[0, :]
    dfs(0, [0], inc0[0].copy(), S0)
    return sols, nodes[0]
# validation: planted M0 for a random Z must be found
random.seed(1)
for trial in range(3):
    Z = Zs[random.randrange(len(Zs))]
    cand = [i for i in range(1, R) if i not in Z]
    M0 = [0] + sorted(random.sample(cand, 7))
    m = ind[M0].sum(axis=0); z = ind[list(Z)].sum(axis=0)
    def corr(a, b): return np.rint(np.fft.ifft(np.fft.fft(a) * np.conj(np.fft.fft(b))).real).astype(np.int64)
    target = 2 * corr(m, m) + corr(z, m) + corr(m, z)
    sols, nd = search(Z, target)
    print('planted', M0, 'found' if tuple(M0) in sols else 'MISSED', 'solutions', len(sols), 'nodes', nd); sys.stdout.flush()
target = np.full(v, 11, dtype=np.int64)
tot = 0; allsol = []; t0 = time.time()
for Z in Zs:
    sols, nd = search(Z, target); tot += nd; allsol += [(Z, s) for s in sols]
    print('Z', Z, 'nodes', nd, 'solutions', len(sols), f'{time.time() - t0:.0f}s'); sys.stdout.flush()
print('TOTAL nodes', tot, 'solutions', len(allsol))
for Z, M in allsol[:3]:
    D = np.ones(v, dtype=np.int64); D -= ind[list(Z)].sum(axis=0); D -= 2 * ind[list(M)].sum(axis=0)
    A = np.rint(np.fft.ifft(np.abs(np.fft.fft(D)) ** 2).real).astype(np.int64); print('check', A[0], set(A[1:]))
