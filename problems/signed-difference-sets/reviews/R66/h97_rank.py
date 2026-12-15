"""(5) rank step: for every known SDS with v odd and n = 2 mod 4 (no multiplier, any gcd), the F_2-rank of the group
matrix of E = D + eps G (s + eps v odd) is (v + 1)/2; and the same for every SDS found by h97_brute (Z7, Z23)."""
import glob, itertools, math, os
from h97_rules import *
from h97_known import load, DIRS, is_sds, add, neg


def rank_gf2(rows):
    piv = {}
    r = 0
    for x in rows:
        while x:
            h = x.bit_length() - 1
            if h in piv:
                x ^= piv[h]
            else:
                piv[h] = x
                r += 1
                break
    return r


def group_rank(D, shape):
    els = list(itertools.product(*[range(m) for m in shape]))
    idx = {e: i for i, e in enumerate(els)}
    s = sum(D.values())
    v = len(els)
    eps = 0 if s % 2 else 1
    Ebar = [((1 if e in D else 0) + eps) % 2 for e in els]
    rows = []
    for x in els:
        bits = 0
        for y in els:
            if Ebar[idx[add(x, neg(y, shape), shape)]]:
                bits |= 1 << idx[y]
        rows.append(bits)
    return rank_gf2(rows), (v + 1) // 2, s, eps


done = set()
for d in DIRS:
    for p in sorted(glob.glob(d + "/O*.txt")):
        r = load(p)
        if r is None:
            continue
        shape, v, k, lam, D = r
        n = k - lam
        if v % 2 == 0 or n % 4 != 2 or v > 1500:
            continue
        key = (os.path.basename(p), shape, k, lam)
        if key in done:
            continue
        done.add(key)
        assert is_sds(D, shape, k, lam)
        rk, half, s, eps = group_rank(D, shape)
        print(key[0], shape, (v, k, lam), "n", n, "s", s, "eps", eps, "rank", rk, "(v+1)/2", half, "OK" if rk == half else "FAIL")
