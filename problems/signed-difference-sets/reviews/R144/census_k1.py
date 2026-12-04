"""R144: the k = v - 1 rows of the case table (papers/P2/data/cases.tsv at a git revision) against claims (1)-(3).
Usage: python census_k1.py <rev>   (rev = a tag, or WORKTREE for the file on disk)."""
import collections
import csv
import io
import math
import os
import re
import subprocess
import sys

PROB = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
PATH = "papers/P2/data/cases.tsv"


def load(rev):
    if rev == "WORKTREE":
        text = open(os.path.join(PROB, PATH), encoding="utf-8").read()
    else:
        text = subprocess.run(["git", "show", f"{rev}:./{PATH}"], cwd=PROB, capture_output=True, check=True,
                              encoding="utf-8").stdout
    return list(csv.DictReader(io.StringIO(text), delimiter="\t"))


def factor(x):
    f, p = {}, 2
    while p * p <= x:
        while x % p == 0:
            f[p] = f.get(p, 0) + 1; x //= p
        p += 1
    if x > 1:
        f[x] = f.get(x, 0) + 1
    return f


def main():
    rev = sys.argv[1]
    rows = load(rev)
    cnt = collections.Counter()
    notes = collections.defaultdict(list)
    for r in rows:
        v, k, lam = map(int, re.match(r"SDS\((\d+),(\d+),(-?\d+),", r["key"]).groups())
        if k != v - 1:
            continue
        ms = r["key"][r["key"].index("[") + 1:r["key"].index("]")]
        n = k - lam
        st, crit = r["status"], r["sieve_criterion"] or "-"
        m = math.isqrt(n) if n >= 0 else -1
        if n % 2 == 0:
            cls = "n even"
        elif n % 4 == 3:
            cls = "n=3 mod 4, lam=-1" if lam == -1 else "n=3 mod 4, lam!=-1"
        elif n == 1:
            cls = "n=1"
        elif lam == -1:
            cls = "n=1 mod 4, lam=-1"
        elif (v, lam) == (243, 161):
            cls = "(243,242,161)"
        else:
            cls = "n=1 mod 4, other"
        cnt[(cls, st)] += 1
        cnt[(cls, st, crit)] += 0
        if cls == "n=3 mod 4, lam!=-1" and crit == "complement":
            notes["complement"].append(f"{r['id']} {r['key']}")
        if cls in ("n=1 mod 4, lam=-1", "n=3 mod 4, lam=-1", "(243,242,161)", "n=1"):
            notes[cls].append(f"{r['id']} {r['key']} {st} {crit}")
        if cls == "n=1 mod 4, other":
            f = factor(v)
            lemma21 = v % 2 == 1 and v % n == 0 and all(n % p == 0 for p in f)
            mdiv = m * m == n and v % m == 0 and (v - 1 - 2 * ((v - 1 - math.isqrt((v - 1) * (1 + lam))) // 2)) % m == 0
            cnt[(cls, st, "Lemma 2.1 holds" if lemma21 else "Lemma 2.1 fails",
                 "m|v,m|s holds" if mdiv else "m|v or m|s fails")] += 1
            if st != "none":
                notes["n=1 mod 4 other, not none"].append(f"{r['id']} {r['key']} {st} n={n} m|v={m * m == n and v % m == 0}")
        if st not in ("none", "exists", "open"):
            notes["odd status"].append(f"{r['id']} {r['key']} {st}")
        if cls == "n even" and st != "none":
            notes["n even, not none"].append(f"{r['id']} {r['key']} {st}")
        if cls == "n=3 mod 4, lam!=-1" and st != "none":
            notes["n=3 mod 4 lam!=-1, not none"].append(f"{r['id']} {r['key']} {st}")
    print(f"rev {rev}: k = v - 1 rows by class and status")
    for key, c in sorted(cnt.items()):
        if len(key) == 2 or c:
            print("  ", key, c)
    for key in ("n even, not none", "n=3 mod 4 lam!=-1, not none", "n=1 mod 4 other, not none", "odd status",
                "n=1", "n=1 mod 4, lam=-1", "n=3 mod 4, lam=-1", "(243,242,161)"):
        print(f"{key}: {len(notes[key])}")
        for line in notes[key]:
            print("    ", line)
    print(f"complement-credited rows with k = v - 1, n = 3 mod 4, lam != -1: {len(notes['complement'])}")
    print("    ", "; ".join(notes["complement"]))


if __name__ == "__main__":
    main()
