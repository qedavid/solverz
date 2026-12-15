"""Exhaustive SDS search for given (shape, k, lam): supports through index 0 (k < v), m = (k - s)/2 minus signs (s >= 0
by negation). Shift-by-shift filtering. For every SDS found: check W2's identity (C9 translate fixed by 2, S + S^-1 = 1 + G)
when W2's hypotheses hold, and PZ's planar zero set when PZ applies. Usage: python h97_brute.py  (runs the built-in list)"""
import ctypes, itertools, math, sys, time
import numpy as np
from h97_rules import w2_hyp, pz_planar

if sys.platform == "win32":
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)


def tables(shape):
    v = math.prod(shape)
    co = np.array(np.unravel_index(np.arange(v), shape)).T
    addt = np.ravel_multi_index(((co[:, None, :] + co[None, :, :]) % np.array(shape)).transpose(2, 0, 1), shape)
    negt = np.ravel_multi_index(((-co) % np.array(shape)).T, shape)
    mult = lambda t: np.ravel_multi_index(((t * co) % np.array(shape)).T, shape)
    return v, co, addt, negt, mult


def search(shape, k, lam, chunk=200000):
    v, co, addt, negt, mult = tables(shape)
    n = k - lam
    s2 = n + lam * v
    s = math.isqrt(s2)
    assert s * s == s2 and (k - s) % 2 == 0 and s <= k
    m = (k - s) // 2
    if k < v:
        supports = (tuple((0,) + c) for c in itertools.combinations(range(1, v), k - 1))
    else:
        supports = iter([tuple(range(v))])
    minus_pos = list(itertools.combinations(range(k), m))
    found, tested = [], 0
    buf = []

    def flush(buf):
        A = np.zeros((len(buf), v), dtype=np.int8)
        for i, (sup, mp) in enumerate(buf):
            A[i, list(sup)] = 1
            if mp:
                A[i, [sup[j] for j in mp]] = -1
        keep = np.arange(len(A))
        A32 = A.astype(np.int32)
        for g in range(1, v):
            sh = addt[:, g]  # x + g
            ac = np.einsum("ij,ij->i", A32[keep], A32[keep][:, sh])
            keep = keep[ac == lam]
            if len(keep) == 0:
                break
        return [A[i].copy() for i in keep]

    for sup in supports:
        for mp in minus_pos:
            buf.append((sup, mp))
            if len(buf) >= chunk:
                tested += len(buf)
                found += flush(buf)
                buf = []
    if buf:
        tested += len(buf)
        found += flush(buf)
    return found, tested, (v, co, addt, negt, mult, s)


def w2_identity(D, tb):
    v, co, addt, negt, mult, s = tb
    shape_e = None
    # C9 translate: c = alpha * sum D(x) x with alpha = s^-1 mod v (computed coordinatewise)
    ssum = int(D.sum())
    alpha = pow(ssum % v, -1, v)
    cen = (D.astype(np.int64)[:, None] * co).sum(axis=0)
    c = (alpha * cen)
    # D'(x) = D(x + c)
    shape = tuple(int(x) for x in co.max(axis=0) + 1)
    cidx = np.ravel_multi_index(tuple(c % np.array(shape)), shape)
    Dp = D[addt[:, cidx]]
    two = mult(2)
    fixed = np.array_equal(Dp[two], Dp)  # D'(2x) = D'(x)
    S = (Dp != 0).astype(np.int64)
    ident = (S + S[negt]) % 2
    target = np.ones(v, dtype=np.int64); target[0] = 0
    return bool(fixed), bool(np.array_equal(ident, target))


def planar_zeros(D, tb):
    v, co, addt, negt, mult, s = tb
    Z = (D == 0).astype(np.int64)
    ok = True
    for g in range(1, v):
        if int((Z * Z[addt[:, g]]).sum()) != 1:
            ok = False
    return ok


CASES = [
    # W2 kills (predicted none)
    ((19,), 7, 1), ((19,), 16, 10), ((25,), 9, 3), ((5, 5), 9, 3), ((25,), 25, 11), ((5, 5), 25, 11),
    ((27,), 23, 13), ((3, 9), 23, 13), ((3, 3, 3), 23, 13), ((29,), 8, 2), ((29,), 29, 7), ((43,), 7, 1),
    ((9,), 9, -1), ((3, 3), 9, -1), ((17,), 17, -1),
    # W2 allowed (sets exist; identity must hold)
    ((7,), 3, 1), ((7,), 4, 2), ((23,), 11, 5), ((23,), 12, 6),
    # PZ controls (lambda even, d(d-1) = v-1)
    ((7,), 4, 0), ((13,), 9, 0), ((13,), 9, 6), ((21,), 16, 12),
    # hypothesis-necessity controls: v odd, n = 2 mod 4 but 2 not in M, or n = 0 mod 4
    ((21,), 5, 1), ((15,), 7, 3), ((13,), 4, 1),
]


def main():
    cases = CASES if len(sys.argv) < 2 else [CASES[int(i)] for i in sys.argv[1:]]
    for shape, k, lam in cases:
        t0 = time.time()
        found, tested, tb = search(shape, k, lam)
        v = math.prod(shape)
        hyp, why = w2_hyp(v, k - lam, shape)
        line = f"{shape} ({v},{k},{lam}) W2hyp={hyp} tested={tested} found={len(found)}"
        if hyp and found:
            res = [w2_identity(D, tb) for D in found]
            line += f" fixed_by_2={sum(r[0] for r in res)} identity={sum(r[1] for r in res)}"
            line += f" k_in_range={k in ((v-1)//2, (v+1)//2)}"
        if pz_planar(v, k, lam) and found:
            line += f" PZ_planar_zero_sets={sum(planar_zeros(D, tb) for D in found)}"
        line += f" [{time.time()-t0:.1f}s] ({why})"
        print(line, flush=True)


if __name__ == "__main__":
    main()
