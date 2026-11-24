"""Descent D on every stored object and every coordinate quotient: congruence, autocorrelation of T, value range,
D-sds candidates (own enumeration, negative lambda' allowed, exact box).  Also a negative control: primes NOT
self-conjugate (q | n, q prime to |H|, q^2 | n) -- the congruence should fail somewhere."""
import math, sys
from ucom import *


def dsds_candidates(h, n1, mp, c, s, n_lc):
    """All (k1, s1signed, b) with F = b + mp*T', T' in {0,+-1}: sum = s (s signed), sum sq = n + lam c, box exact."""
    out = []
    for k1 in range(0, h + 1):
        lam1 = k1 - n1
        S1 = k1 + lam1 * (h - 1)
        r = isqrt_exact(S1)
        if r is None:
            continue
        for s1 in {r, -r}:
            num = s - mp * s1
            if num % h:
                continue
            b = num // h
            if h * b * b + 2 * b * mp * s1 + mp * mp * k1 != n_lc:
                continue
            # values b - mp (count neg), b (h - k1), b + mp (count pos); pos - neg = s1, pos + neg = k1
            pos, neg = (k1 + s1) // 2, (k1 - s1) // 2
            if (k1 + s1) % 2 or pos < 0 or neg < 0:
                continue
            ok = (pos == 0 or abs(b + mp) <= c) and (neg == 0 or abs(b - mp) <= c) and (h - k1 == 0 or abs(b) <= c)
            if ok:
                out.append((k1, lam1, s1, b))
    return out


if __name__ == "__main__":
    nq = nm = viol = sdsok = negfail = negtest = 0
    for name, (ms, v, k, lam, D) in objects():
        n = k - lam
        if n <= 1 or len(D) != k:
            continue
        s = sum(D.values())
        fn = factor(n)
        for ds, inv in coord_quotients(ms):
            h = math.prod(ds)
            if h < 2 or h > 2000:
                continue
            e = inv[-1]; c = v // h
            F = contract(D, ds)
            els = elements(ds)
            Fv = [F.get(x, 0) for x in els]
            mp = 1
            for q, a in fn.items():
                if h % q == 0:
                    continue
                if selfconj(q, e):
                    if a % 2:
                        print("C5-ODD VIOLATION", name, ds); viol += 1
                    mp *= q ** (a // 2)
                elif a >= 2:
                    negtest += 1
                    if len({x % q for x in Fv}) > 1:
                        negfail += 1
            nq += 1
            if mp < 2:
                continue
            nm += 1
            if len({x % mp for x in Fv}) != 1:
                print("CONGRUENCE VIOLATION", name, ds, mp); viol += 1; continue
            b0 = min(Fv)
            T = {x: (F.get(x, 0) - b0) // mp for x in els}
            n1 = n // (mp * mp)
            ac = autocorr(T, ds)
            z = tuple(0 for _ in ds)
            mus = {ac[g] for g in els if g != z}
            if len(mus) != 1 or ac[z] - next(iter(mus)) != n1:
                print("AUTOCORR VIOLATION", name, ds, mp, n1, sorted(mus)[:5], ac[z]); viol += 1; continue
            L = (2 * c) // mp
            vals = sorted(set(T.values()))
            if vals[-1] - vals[0] > L:
                print("RANGE VIOLATION", name, ds); viol += 1
            if L <= 2 and n1 > 1:
                # T' = T - shift with values in {-1,0,1}: pick shift so that T' in {-1,0,1}
                for sh in range(vals[-1] - 1, vals[0] + 2):
                    Tp = {x: T[x] - sh for x in els}
                    if all(-1 <= y <= 1 for y in Tp.values()):
                        break
                k1 = sum(1 for y in Tp.values() if y); s1 = sum(Tp.values())
                cands = dsds_candidates(h, n1, mp, c, s, n + lam * c)
                hit = any(cc[0] == k1 and cc[2] == s1 for cc in cands)
                print("DSDS", name, (v, k, lam), ms, "H", inv, "c", c, "mp", mp, "n1", n1, "k1", k1, "s1", s1,
                      "in_cands" if hit else "NOT IN CANDIDATES", [cc[:3] for cc in cands])
                if hit:
                    sdsok += 1
                else:
                    viol += 1
    print("quotients", nq, "with m'>=2", nm, "violations", viol, "D-sds instances matched", sdsok,
          "negative control: non-self-conj tests", negtest, "congruence failed", negfail)
