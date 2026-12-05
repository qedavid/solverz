"""E33: the worked case's quotient counts (P2 §9.4, \\wkImg*), validated by brute force.

worked.contractions(H, c, n, lam, s) lists the integer vectors W on a quotient H of the worked case's group with
W W^(-1) = n + lam c H, |W(h)| <= c, sum W = s (C3), opencases.py then keeps those passing C4. Here: every vector of
[-c, c]^|H| is tested directly (no pruning) on the quotients small enough (Z3, Z5), and the counts are compared;
for Z3 x Z3 (11^9 vectors) the brute force runs over the vectors with sum s only, by a meet-in-the-middle on sums.
python check.py -> check.out
"""
import itertools
import math
import os
import sys
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
PROB = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, os.path.join(PROB, "papers", "P2", "data", "open"))
import worked  # noqa: E402

V, K, LAM, N = 45, 33, 2, 31  # N280 (45, 33, 2) on Z3 x Z15
S = math.isqrt(N + LAM * V)
QUOTIENTS = ([3], [5], [3, 3])


def autocorr_ok(w, H, c):
    els = list(itertools.product(*[range(m) for m in H]))
    idx = {e: i for i, e in enumerate(els)}
    for g in els[1:]:
        tot = sum(w[i] * w[idx[tuple((a + b) % m for a, b, m in zip(e, g, H))]] for i, e in enumerate(els))
        if tot != LAM * c:
            return False
    return sum(x * x for x in w) == N + LAM * c


def brute(H, c):
    h = math.prod(H)
    out = []
    if h <= 5:
        for w in itertools.product(range(-c, c + 1), repeat=h):
            if sum(w) == S and autocorr_ok(w, H, c):
                out.append(w)
        return out
    half = h // 2  # meet in the middle on the sum
    right = defaultdict(list)
    for b in itertools.product(range(-c, c + 1), repeat=h - half):
        if sum(x * x for x in b) <= N + LAM * c:
            right[sum(b)].append(b)
    for a in itertools.product(range(-c, c + 1), repeat=half):
        qa = sum(x * x for x in a)
        if qa > N + LAM * c:
            continue
        for b in right.get(S - sum(a), ()):
            if qa + sum(x * x for x in b) == N + LAM * c and autocorr_ok(a + b, H, c):
                out.append(a + b)
    return out


def main():
    lines = [f"N280 ({V},{K},{LAM}), n = {N}, s = {S}"]
    for H in QUOTIENTS:
        c = V // math.prod(H)
        mine = sorted(brute(H, c))
        theirs = sorted(worked.contractions(H, c, N, LAM, S))
        c4 = [w for w in theirs if worked.c4_ok(w, c, K)]
        lines.append(f"H = {H}, c = {c}: brute force {len(mine)}, worked.contractions {len(theirs)}, equal {mine == theirs}; "
                     f"after C4 (\\wkImg): {len(c4)}")
    open(os.path.join(HERE, "check.out"), "w", encoding="utf-8").write("\n".join(lines) + "\n")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
