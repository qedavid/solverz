"""R140: the cases of Gordon's table with k = v - 1, by n mod 4, status and the family credited (data/cases.tsv at the tag),
and what AJMP (JCTA 67, 1994) Lemma 2.1 / Thm 1.1 with Theorem A.2 would decide.

For an abelian SDS (v, v-1, lambda) with zero at 0 and n = v-1-lambda = 1 (mod 4), Theorem A.2 makes the minus set E a
PDS (v, |E|, mu-1, mu), mu = |E| + (lambda - v + 2)/4, so Delta = 1 + 4(|E| - mu) = n. AJMP Lemma 2.1: v odd, Delta | v,
every prime of v divides Delta (nontrivial E, i.e. n > 1). AJMP Thm 1.1: Paley type (lambda = -1) or (243, 22, 1, 2) up
to complement (lambda = 161).
For n = 3 (mod 4): the count of Theorem A.2's proof gives e(g) + e(-g) = 1, so D is skew, s = 0, lambda = -1.
"""
import collections
import csv
import math
import os
import re

HERE = os.path.dirname(__file__)


def rad_divides(v, n):
    p, x = 2, v
    while p * p <= x:
        if x % p == 0:
            if n % p:
                return False
            while x % p == 0:
                x //= p
        p += 1
    return x == 1 or n % x == 0


def main():
    rows = list(csv.DictReader(open(os.path.join(HERE, "cases-tag.tsv"), encoding="utf-8"), delimiter="\t"))
    cnt = collections.Counter()
    decided = []
    for r in rows:
        v, k, lam = map(int, re.match(r"SDS\((\d+),(\d+),(-?\d+),", r["key"]).groups())
        if k != v - 1:
            continue
        n = k - lam
        if n <= 0:
            continue
        cls = {1: "n=1 mod 4", 3: "n=3 mod 4"}.get(n % 4, "n even")
        cnt[(cls, "lam=-1" if lam == -1 else "lam!=-1", r["status"], r["sieve_criterion"] or "-")] += 1
        if r["status"] != "open":
            continue
        if n % 4 == 3 and lam != -1:
            decided.append((r["id"], r["key"], "skew: lambda must be -1"))
        if n % 4 == 1 and n > 1:
            ok_lemma = v % 2 == 1 and v % n == 0 and rad_divides(v, n)
            ok_thm = lam == -1 or (v, lam) == (243, 161)
            if not (ok_lemma and ok_thm):
                decided.append((r["id"], r["key"], f"AJMP: n={n}, n|v {v % n == 0}, Lemma 2.1 {ok_lemma}, Thm 1.1 {ok_thm}"))
    for key, c in sorted(cnt.items()):
        print(key, c)
    print("open cases decided by the one-zero classification:")
    for d in decided:
        print("  ", d)
    # N29069 arithmetic
    v, k, lam = 325, 324, 99
    n = k - lam
    s2 = n + lam * v
    s = math.isqrt(s2)
    print(f"(325,324,99): n = {n}, s^2 = {s2} = {s}^2")
    for ss in (s, -s):
        E = (k - ss) // 2
        mu = E + (lam - v + 2) // 4
        delta = 1 + 4 * (E - mu)
        lr, ls = (-1 + math.isqrt(delta)) // 2, (-1 - math.isqrt(delta)) // 2
        f = (-(E) - ls * (v - 1)) // (lr - ls)
        print(f"  s = {ss}: E is a ({v}, {E}, {mu - 1}, {mu}) PDS, Delta = {delta}, v mod Delta = {v % delta}; "
              f"eigenvalues {lr}, {ls}, multiplicities {f}, {v - 1 - f}")


if __name__ == "__main__":
    main()
