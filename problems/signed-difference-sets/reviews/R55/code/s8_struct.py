"""O4: S8's structure on every verified known set whose group meets the hypotheses (and on Z_q^2 x V groups that fail them)."""
import numpy as np, itertools, math, collections
import known, s8_check as s8

def split(shape, q):
    ucoords = [i for i, a in enumerate(shape) if a % q == 0]
    return ucoords

def fibres(arr, shape, q):
    """dict V-key -> q x q array"""
    uc = split(shape, q)
    assert len(uc) == 2
    F = collections.defaultdict(lambda: np.zeros((q, q), dtype=np.int64))
    for idx in itertools.product(*[range(a) for a in shape]):
        val = arr[idx]
        if val == 0: continue
        u = (idx[uc[0]] % q, idx[uc[1]] % q)
        vkey = tuple((idx[i] % (shape[i] // q)) if i in uc else idx[i] for i in range(len(shape)))
        F[vkey][u] += val
    return F

def lines(q):
    """slope -> list of q lines (each a q x q 0/1 array); slope = direction (1, t) or (0, 1)."""
    out = {}
    dirs = [(1, t) for t in range(q)] + [(0, 1)]
    for d in dirs:
        Ls = []; seen = set()
        for p in itertools.product(range(q), repeat=2):
            pts = frozenset(((p[0] + j * d[0]) % q, (p[1] + j * d[1]) % q) for j in range(q))
            if pts in seen: continue
            seen.add(pts)
            A = np.zeros((q, q), dtype=np.int64)
            for x in pts: A[x] = 1
            Ls.append(A)
        out[d] = Ls
    return out

def decompose(f, q, L):
    """write f = T + sum eps*line (distinct slopes) if possible: returns (T, [(slope, eps)]) or None"""
    total = int(f.sum())
    used = []
    g = f.copy()
    for d, Ls in L.items():
        sums = [int((f * A).sum()) for A in Ls]
        if len(set(sums)) == 1: continue
        base = collections.Counter(sums).most_common(1)[0][0]
        odd = [i for i, s_ in enumerate(sums) if s_ != base]
        if len(odd) != 1 or abs(sums[odd[0]] - base) != q: return None
        eps = (sums[odd[0]] - base) // q
        used.append((d, eps)); g = g - eps * Ls[odd[0]]
    if len(set(g.reshape(-1).tolist())) != 1: return None
    return int(g[0, 0]), used

if __name__ == '__main__':
    ok = bad = 0; nothyp = collections.Counter(); Lcache = {}
    for name, shape, (v, k, lam), arr in known.all_known():
        n = k - lam; q = math.isqrt(n)
        if q * q != n or q < 3 or not s8.is_prime(q) or s8.p_part_shape(shape, q) != [q, q] or v == q * q: continue
        h = s8.hyp(v, k, lam, shape)
        if q not in Lcache: Lcache[q] = lines(q)
        F = fibres(arr, shape, q)
        c = v // (q * q)
        dec = {vk: decompose(F[vk], q, Lcache[q]) for vk in set(F) | set()}
        # fibres absent from F are zero blocks: fine
        good = all(d is not None for d in dec.values())
        if good:
            slopes = [d for x in dec.values() for d, _ in x[1]]
            good = len(slopes) == len(set(slopes)) == q + 1 and all(abs(x[0]) <= 1 for x in dec.values())
            taus = sorted([int(F[vk].sum()) // q for vk in dec] + [0] * (c - len(dec)))
            cnt = collections.Counter(taus)
            good = good and (len(cnt) == 1 and False or (len(cnt) == 2 and min(cnt.values()) == 1 and abs(max(cnt) - min(cnt)) == 1))
        if h:
            if good: ok += 1
            else: bad += 1; print("HYP SET NOT BLOCK:", name, shape, (v, k, lam))
        else:
            nothyp[good] += 1; print("outside hypotheses:", name, shape, (v, k, lam), "block structure" if good else "not block")
    print("sets under the hypotheses with the block structure:", ok, "without:", bad, "| outside hypotheses:", dict(nothyp))
