"""Re-check every C29 hit the old scan lacks, from the Rust witness and MaCombRule's hypotheses, by brute force.
Usage: python verify_c29.py <t> (reads out/<t>_compare.tsv); prints failures and a count."""
import re, sys
from math import gcd


def factorint(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out

OUT = __import__("os").path.join(__import__("os").path.dirname(__file__), "out")


def parts(orders):
    d = {}
    for m in orders:
        for p, e in factorint(m).items():
            d.setdefault(p, []).append(e)
    return {p: sorted(es, reverse=True) for p, es in d.items()}


def is_quotient(h, g):
    for p, es in h.items():
        ge = g.get(p, [])
        if len(es) > len(ge) or any(a > b for a, b in zip(es, ge)):
            return False
    return True


def self_conj(p, e):
    if e <= 2:
        return True
    x = 1
    for _ in range(2 * e):
        x = x * p % e
        if x == e - 1:
            return True
    return False


def main():
    t = sys.argv[1]
    ok = bad = 0
    for line in open(f"{OUT}/{t}_compare.tsv", encoding="utf-8").readlines()[1:]:
        key, in_old, in_new, old_rules, new_rules = line.rstrip("\n").split("\t")
        if "C29:" not in new_rules or "C29" in old_rules.split(","):
            continue
        w = re.search(r"C29: H=\[([\d,]+)\] p=(\d+) b=(\d+) Q=(\d+) c=(\d+)", new_rules)
        hs, p, b, Q, c = [int(x) for x in w.group(1).split(",")], *map(int, w.groups()[1:])
        nums = re.match(r"\w+\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", key)
        v, k, lam = int(nums[1]), int(nums[2]), int(nums[3])
        gs = [int(x) for x in nums[4].split(",")]
        n = k - lam
        g, h = parts(gs), parts(hs)
        N = 1
        for m in hs:
            N *= m
        expH = 1
        for m in hs:
            expH = expH * m // gcd(expH, m)
        fn = factorint(n)
        conds = [
            is_quotient(h, g), v == c * N, len(h.get(p, [])) == 1,  # H = Z_{p^j} x K quotient, c = v/|H|
            self_conj(p, expH // p ** h[p][0]),  # p s.c. on K
            fn.get(p, 0) >= 2 * b and b >= 1,
        ]
        qprod = 1
        for q, a in fn.items():  # the q's: q | n, q^2 | n, q ∤ |H|, q s.c. mod exp H
            if q != p and a >= 2 and N % q != 0 and self_conj(q, expH):
                qprod *= q ** (a // 2)
        conds += [qprod == Q, Q > 1, p ** b * Q > 2 * c]
        if all(conds):
            ok += 1
        else:
            bad += 1
            print("FAIL", key, new_rules, conds)
    print(t, "C29 extra hits re-checked:", ok, "ok,", bad, "failed")


if __name__ == "__main__":
    main()
