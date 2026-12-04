"""E29: the no-loss count of rem:ma-noncyclic (\\noLossExists), recomputed and validated.

The claim: Result thm:ma with the whole Sylow p-subgroup S in place of a cyclic Z_{p^j} would exclude every case with
p^b > 2v/(|S| |K'|) (b = floor(v_p(n)/2) >= 1, p | v, K' the largest quotient of the p'-part K of G with p
self-conjugate mod exp K'), among them \\noLossExists cases that have a set.
python check.py -> check.out. Independent of papers/P2/data/noloss/noloss.py (numbers.py's code): own factorization,
self-conjugacy by the multiplicative order, K' as max over m | exp K of |K/mK|. Compared row by row with noloss.analyse.
Controls: (1) the cyclic form (S replaced by its largest cyclic factor, Result thm:ma itself, a Lean theorem) must fire
on no case with a set; (2) every case with a set that the no-loss form excludes has a Lean-checked set (instances.csv's
lean column names an Answer/SetRows/... hasSDS theorem); (3) hand checks of three cases (printed).
"""
import csv
import math
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PROB = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(PROB, "papers", "P2", "data", "noloss"))
import noloss  # noqa: E402  (the paper's code, compared against)

KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
EXISTS = "exists"
HAS_SDS = "hasSDS"
HAND = ("N3", "N2554", "N14598")  # printed in full for a hand check


def pfactor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            out[p] = out.get(p, 0) + 1
            n //= p
        p += 1 if p == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def order_mod(a, m):
    x, k = a % m, 1
    while x != 1:
        x, k = x * a % m, k + 1
    return k


def sc(p, m):
    """-1 lies in <p> mod m (m prime to p); m <= 2: yes."""
    if m <= 2:
        return True
    o = order_mod(p, m)
    return o % 2 == 0 and pow(p, o // 2, m) == m - 1


def split(ms, p):
    """(p-parts, p'-parts) of the invariant factors."""
    pp = [p ** pfactor(m).get(p, 0) for m in ms]
    return [x for x in pp if x > 1], [m // x for m, x in zip(ms, pp) if m // x > 1]


def margins(v, k, lam, ms):
    """[(p, b, |S|, exp S, |K'|, fires_cyc, fires_full)] per prime p | gcd(v, n) with b >= 1."""
    n = k - lam
    out = []
    if n <= 0:
        return out
    for p, a in sorted(pfactor(n).items()):
        b = a // 2
        if b < 1 or v % p:
            continue
        S, K = split(ms, p)
        eK = math.lcm(*K) if K else 1
        kp = max(math.prod(math.gcd(x, m) for x in K) for m in range(1, eK + 1) if eK % m == 0 and sc(p, m))
        oS, eS = math.prod(S), max(S)
        out.append((p, b, oS, eS, kp, p ** b * eS * kp > 2 * v, p ** b * oS * kp > 2 * v))
    return out


def main():
    rows = list(csv.DictReader(open(os.path.join(PROB, "instances.csv"), encoding="utf-8")))
    diff, fire_full, fire_cyc, unlean, lines = [], [], [], [], []
    for r in rows:
        m = KEY.fullmatch(r["key"])
        v, k, lam, ms = int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]
        mine = margins(v, k, lam, ms)
        full, cyc = any(x[6] for x in mine), any(x[5] for x in mine)
        rec = noloss.analyse(v, k, lam, ms)
        theirs_full = max((x[7] for x in rec), default=0.0) > 1
        if full != theirs_full:
            diff.append(r["id"])
        if r["status"] == EXISTS:
            if full:
                fire_full.append(r["id"])
                if HAS_SDS not in r["lean"]:
                    unlean.append(r["id"])
            if cyc:
                fire_cyc.append(r["id"])
        if r["id"] in HAND:
            lines.append(f"hand {r['id']} {r['key']} {r['status']}: (p, b, |S|, exp S, |K'|, cyc, full) = {mine}")
    lines = [f"rows {len(rows)}; disagreements with noloss.analyse (no-loss form fires): {len(diff)} {diff[:20]}",
             f"cases with a set the no-loss form excludes: {len(fire_full)} (\\noLossExists)",
             f"  of them without a Lean hasSDS theorem in instances.csv: {len(unlean)} {unlean[:20]}",
             f"control: cases with a set the cyclic form (thm:ma) excludes: {len(fire_cyc)} {fire_cyc[:20]}"] + lines
    open(os.path.join(HERE, "check.out"), "w", encoding="utf-8").write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
