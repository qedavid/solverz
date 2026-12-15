"""Exact check of the join's 38 sets: own code, plain integers."""
import itertools, re, sys

SETS = r"problems/signed-difference-sets/scratch/library/coverage/join/sets.tsv"
RESULTS = r"problems/signed-difference-sets/scratch/library/coverage/join/results.tsv"
KEY = re.compile(r"SDS\((\d+),(\d+),(\d+),\[([\d,]+)\]\)")
SYM = {"+": 1, "-": -1, "0": 0}

def check(key, word):
    v, k, lam, mods = KEY.fullmatch(key).groups()
    v, k, lam = int(v), int(k), int(lam)
    mods = [int(a) for a in mods.split(",")]
    prod = 1
    for a in mods:
        prod *= a
    elems = list(itertools.product(*[range(a) for a in mods]))  # lexicographic order
    problems = []
    if prod != v: problems.append(f"group order {prod} != v {v}")
    if len(word) != v: problems.append(f"length {len(word)} != v")
    if any(ch not in SYM for ch in word): problems.append("bad symbol")
    if problems: return False, problems
    D = {g: SYM[ch] for g, ch in zip(elems, word)}
    supp = sum(1 for x in D.values() if x)
    if supp != k: problems.append(f"support {supp} != k {k}")
    n = k - lam
    sub = lambda g, d: tuple((x - y) % a for x, y, a in zip(g, d, mods))
    bad = 0
    for d in elems:
        val = sum(D[g] * D[sub(g, d)] for g in elems)
        want = n + lam if all(x == 0 for x in d) else lam
        if val != want: bad += 1
    if bad: problems.append(f"{bad} shifts fail DD^(-1) = n + lam G")
    s = sum(D.values())
    if s * s != n + lam * v: problems.append("sum^2 != n + lam v")
    return not problems, problems + [f"n={n} s={s} supp={supp}"]

def main():
    status = {}
    for line in open(RESULTS, encoding="utf-8").read().splitlines()[1:]:
        f = line.split("\t"); status[f[0]] = (f[1], f[5])
    rows = [l.split("\t") for l in open(SETS, encoding="utf-8").read().splitlines()[1:] if l.strip()]
    ok = 0
    for rid, key, word, _ in rows:
        good, info = check(key, word)
        rk, st = status.get(rid, ("?", "?"))
        keymatch = rk == key and st == "exists"
        ok += good and keymatch
        print(rid, key, "PASS" if good else "FAIL", "results:", st, "key-match" if rk == key else f"KEY MISMATCH {rk}", "; ".join(info))
    print(f"{ok} of {len(rows)} pass and match results.tsv")

main()
