"""E25: every (27, 17, 8) SDS with its single minus point at 0 on a group of order 27, exhaustively.

s^2 = k + lam(v - 1) = 225, so s = 15 up to negation (C1, C2) and an SDS has (k - s)/2 = 1 minus point;
translating it to 0 (C2) loses nothing. The search runs over all C(26, 16) supports of the 16 plus points.
usage: python search.py <invariant factors, e.g. 3,9> [out file for the sets]
"""
import itertools
import sys
import time

import numpy as np

K, LAM, MINUS = 17, 8, 1
BATCH = 200_000


def group(mods):
    """Elements of Z_m1 x ... x Z_mr as tuples, index of each, and the shift table add[g][x] = x + g."""
    elems = list(itertools.product(*[range(m) for m in mods]))
    index = {e: i for i, e in enumerate(elems)}
    add = np.array([[index[tuple((a + b) % m for a, b, m in zip(x, g, mods))] for x in elems] for g in elems],
                   dtype=np.int64)
    return elems, add


def autocorr_plain(d, add):
    """Independent check in plain Python: sum_x d(x) d(x + g) for every g."""
    v = len(d)
    return [sum(d[x] * d[add[g][x]] for x in range(v)) for g in range(v)]


def search(mods):
    elems, add = group(mods)
    v = len(elems)
    plus = K - MINUS
    found = []
    total = 0
    combos = itertools.combinations(range(1, v), plus)
    while True:
        chunk = list(itertools.islice(combos, BATCH))
        if not chunk:
            break
        idx = np.array(chunk, dtype=np.int64)
        d = np.zeros((len(chunk), v), dtype=np.int8)
        d[np.arange(len(chunk))[:, None], idx] = 1
        d[:, 0] = -1
        ok = np.ones(len(chunk), dtype=bool)
        for g in range(1, v):
            ok &= (d.astype(np.int16) * d[:, add[g]]).sum(axis=1) == LAM
            if not ok.any():
                break
        for row in np.nonzero(ok)[0]:
            dd = [int(t) for t in d[row]]
            ac = autocorr_plain(dd, add)
            assert ac[0] == K and all(a == LAM for a in ac[1:]), "vectorized test disagrees with plain check"
            found.append(dd)
        total += len(chunk)
    return elems, total, found


def main():
    mods = [int(t) for t in sys.argv[1].split(",")]
    t0 = time.time()
    elems, total, found = search(mods)
    print(f"(27,17,8) on Z_{' x Z_'.join(map(str, mods))}: supports {total}, SDS with the minus at 0: {len(found)}"
          f" ({time.time() - t0:.1f} s)", flush=True)
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w", encoding="utf-8", newline="\n") as f:
            f.write(f"# {len(found)} SDS (27,17,8) on Z_{' x Z_'.join(map(str, mods))}; one per line: "
                    "the elements with sign, minus first\n")
            for dd in found:
                f.write(" ".join(("-" if dd[i] < 0 else "+") + "(" + ",".join(map(str, elems[i])) + ")"
                                 for i in sorted(range(len(dd)), key=lambda i: dd[i]) if dd[i]) + "\n")


if __name__ == "__main__":
    main()
