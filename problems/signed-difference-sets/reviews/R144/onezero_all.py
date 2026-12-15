"""R144: every SDS with k = v - 1 (zero at the identity, WLOG by a right translate) in every abelian group of order
2..MAXV and in 15 nonabelian groups of order 6..18, by exhausting all 2^(v-1) sign vectors. Checks:
 (3) n = 3 mod 4  =>  D(g^-1) = -D(g) for g != e, v odd, s = 0, lambda = -1   (any group)
 (1) n = 1 mod 4  =>  D(g^-1) = D(g), E (minus points) a PDS (v, |E|, mu-1, mu), mu = |E| + (lambda-v+2)/4, and
     n = 1 or lambda = -1 (the third AJMP family has v = 243, out of range)
 (0) n even never occurs; abelian n = m^2: m | s and m | v (Fourier inversion at the hole and at a supported point).
SDS condition: for g != e, sum_y D(g y) D(y) = lambda (coefficient of g in D D^(-1)).
"""
import sys
import collections
import math
import os

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import groups  # noqa: E402

MAXV = int(sys.argv[1]) if len(sys.argv) > 1 else 21


def sds_one_zero(tab, inv):
    v = len(tab)
    m = v - 1
    out = []
    chunk = 1 << 18
    total = 1 << m
    for start in range(0, total, chunk):
        idx = np.arange(start, min(total, start + chunk), dtype=np.int64)
        bits = ((idx[:, None] >> np.arange(m)[None, :]) & 1).astype(np.int8)
        P = np.zeros((len(idx), v), dtype=np.int8)
        P[:, 1:] = 1 - 2 * bits
        alive = np.ones(len(idx), dtype=bool)
        lam = None
        for g in range(1, v):
            Lg = tab[g]  # y -> g y
            c = (P[:, Lg].astype(np.int32) * P).sum(axis=1)
            if lam is None:
                lam = c
            else:
                alive &= (c == lam)
            if not alive.any():
                break
        for r in np.nonzero(alive)[0]:
            out.append((P[r].astype(np.int64), int(lam[r])))
    return out


def check(D, lam, tab, inv, is_abelian):
    v = len(tab)
    k = v - 1
    n = k - lam
    s = int(D.sum())
    errs = []
    assert s * s == n + lam * v, "sum-square identity"
    Dinv = D[inv]
    if n % 2 == 0:
        errs.append("n even")
    elif n % 4 == 3:
        if not (np.array_equal(Dinv[1:], -D[1:]) and v % 2 == 1 and s == 0 and lam == -1):
            errs.append("claim 3")
    else:
        E = (D == -1).astype(np.int64)
        e = int(E.sum())
        mu = e + (lam - v + 2) // 4
        if (lam - v + 2) % 4:
            errs.append("beta not 0 mod 4")
        if not np.array_equal(Dinv, D):
            errs.append("not symmetric")
        # coefficient of g in E E^(-1): sum_y E(g y) E(y)
        for g in range(1, v):
            c = int((E[tab[g]] * E).sum())
            if c != (mu - 1 if E[g] else mu):
                errs.append("not PDS"); break
        if not (n == 1 or lam == -1):
            errs.append("claim 1 family")
        if is_abelian:
            r = math.isqrt(n)
            if r * r == n and (s % r or v % r):
                errs.append("m | s, m | v")
    return n, s, errs


def main():
    summary = collections.Counter()
    bad = []
    cases = []
    for v in range(2, MAXV + 1):
        for ms in groups.abelian_types(v):
            cases.append(("Z" + "xZ".join(map(str, ms)), groups.abelian(ms), True))
    for name, tg in groups.nonabelian_small().items():
        cases.append((name, tg, False))
    for name, (tab, inv), ab in cases:
        v = len(tab)
        found = sds_one_zero(tab, inv)
        per = collections.Counter()
        for D, lam in found:
            n, s, errs = check(D, lam, tab, inv, ab)
            per[(lam, n % 4, "skew" if np.array_equal(D[inv][1:], -D[1:]) else
                 "sym" if np.array_equal(D[inv], D) else "neither")] += 1
            summary[("abelian" if ab else "nonabelian", "n=%d mod 4" % (n % 4), "lam=-1" if lam == -1 else
                     "n=1" if n == 1 else "other")] += 1
            if errs:
                bad.append((name, lam, errs))
        print(f"{name:12s} v={v:2d}: {len(found):5d} sets  " +
              ", ".join(f"lam={l} n%4={q} {t}: {c}" for (l, q, t), c in sorted(per.items())), flush=True)
    print("summary:")
    for key, c in sorted(summary.items()):
        print("  ", key, c)
    print("violations:", bad if bad else "none")


if __name__ == "__main__":
    main()
