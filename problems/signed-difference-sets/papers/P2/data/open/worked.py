"""A9 deliverable 3 helper: the numbers behind worked.md for one open row. python worked.py [N280] (seconds, < 50 MB).

Recomputes from the key: C9's multiplier group, self-conjugacy, how q | n splits in Q(zeta_w), the contractions W on the
small quotients (W W^(-1) = n + lam c H, |W(h)| <= c, sum W = s), and lists the row's lines in rules_open/, typology.tsv
and searches.tsv.
"""
import itertools
import math
import os
import sys

import common as c


def contractions(H, c_, n, lam, s):
    """Integer vectors W on the abelian group H (invariant factors) with W W^(-1) = n + lam c H, |W| <= c, sum W = s.
    Enumerated by the value multiset (sum of squares n + lam c fixed), then the autocorrelation is checked."""
    els = list(itertools.product(*[range(m) for m in H]))
    h = len(els)
    sq = n + lam * c_
    idx = {e: i for i, e in enumerate(els)}
    sub = [[idx[tuple((a - b) % m for a, b, m in zip(x, y, H))] for y in els] for x in els]
    out = []

    def rec(i, vec, ssum, ssq):
        rest = h - i
        if ssq > sq or abs(s - ssum) > rest * c_ or (sq - ssq) < (s - ssum) ** 2 / max(rest, 1) - 1e-9:
            return
        if i == h:
            if ssq == sq and ssum == s and all(
                    sum(vec[j] * vec[sub[j][g]] for j in range(h)) == lam * c_ for g in range(1, h)):
                out.append(tuple(vec))
            return
        for x in range(-c_, c_ + 1):
            vec.append(x)
            rec(i + 1, vec, ssum + x, ssq + x * x)
            vec.pop()

    rec(0, [], 0, 0)
    return out


def c4_ok(w, cc, k):
    """C4: coset counts k_h with |W(h)| <= k_h <= c, k_h = W(h) mod 2, sum k_h = k."""
    lo = sum(abs(x) for x in w)
    hi = sum(cc - ((cc - abs(x)) % 2) for x in w)
    return lo <= k <= hi and (k - lo) % 2 == 0


def main():
    rid = sys.argv[1] if len(sys.argv) > 1 else "N280"
    r = next(c.params(x) for x in c.open_rows() if x["id"] == rid)
    v, k, lam, n, ms = r["v"], r["k"], r["lam"], r["n"], r["ms"]
    s = math.isqrt(n + lam * v)
    print(f"{rid} {r['key']}: n = {n}, s^2 = n + lam v = {n + lam * v} (s = {s}), plus/minus = {(k + s) // 2}/{(k - s) // 2}")
    print(f"gcd(v, n) = {r['g']}; C9 group M = {r.get('M')} (|M| = {r.get('Mord')}), M-orbits on G = {r.get('orbits')}")
    for q in c.factorint(n):
        for w in [d for d in c.divisors(r["expG"]) if d > 2]:
            f = len(c.cyclic_subgroup(q, w))
            print(f"  q = {q}, w = {w}: ord_w(q) = {f}, {sum(1 for a in range(1, w) if math.gcd(a, w) == 1) // f} "
                  f"primes over q in Q(zeta_{w}); self-conjugate: {c.self_conjugate(q, w)}")
    # quotients G -> H: for Z3 x Z15 the small ones are Z3, Z5, Z3 x Z3, Z15 (each a quotient of G)
    for H in ([3], [5], [3, 3]):  # Z15 (c = 3, 15 coordinates) is beyond this plain enumeration
        h = math.prod(H)
        if v % h:
            continue
        cc = v // h
        W = [w for w in contractions(H, cc, n, lam, s) if c4_ok(w, cc, k)]
        print(f"  contractions on {H} (c = {cc}): {len(W)} vectors, e.g. {W[0] if W else '-'}")
    for name in ("typology.tsv", "searches.tsv"):
        for line in open(os.path.join(c.HERE, name), encoding="utf-8"):
            if line.startswith(rid + "\t"):
                print(name + ": " + line.rstrip())
    hits = [f for f in os.listdir(os.path.join(c.HERE, "rules_open"))
            if any(l.startswith(rid + "\t") for l in open(os.path.join(c.HERE, "rules_open", f), encoding="utf-8"))]
    print("rules_open lines for the row:", hits or "none (no verified rule fires, no time-out)")


if __name__ == "__main__":
    main()
