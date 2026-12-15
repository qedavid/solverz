"""Markdown tables for the report from the result files."""
import math, collections, os, re
R = r"problems/signed-difference-sets/scratch/library/coverage/join/results.tsv"
J = {l.split("\t")[0]: l.split("\t") for l in open(R).read().splitlines()[1:]}
def nU(rid): return math.prod(int(x) for x in J[rid][3].split("x"))
def load(fn):
    return [l.split("\t") for l in open(fn).read().splitlines() if l.strip()] if os.path.exists(fn) else []
strata = {l.split("\t")[0]: (l.split("\t")[2], l.split("\t")[3]) for l in open("sample.tsv").read().splitlines()[1:]}
S = load("sample_ind10.tsv")
print("## sample (ind10)")
tab = collections.defaultdict(lambda: collections.Counter())
for p in S:
    st = strata[p[0]]; tab[st][p[2]] += 1
print("| stratum (join reason, size) | rows | my none | my exists | undecided |")
print("|---|---|---|---|---|")
tot = collections.Counter()
for st in sorted(tab):
    c = tab[st]; n = sum(c.values()); tot.update(c)
    print(f"| {st[0]}, {'|U| >= 16' if st[1]=='big' else '|U| < 16'} | {n} | {c['none']} | {c['exists']} | {n - c['none'] - c['exists']} |")
n = sum(tot.values()); print(f"| **all** | **{n}** | **{tot['none']}** | **{tot['exists']}** | **{n - tot['none'] - tot['exists']}** |")
print("\nundecided:")
for p in S:
    if p[2] not in ("none", "exists"): print(f"- {p[0]} {p[1]} |U|={nU(p[0])} join: {J[p[0]][6]}; mine: {p[3]}")
print("\nby |U| (sample, my none / rows):", sorted(collections.Counter((nU(p[0]), p[2] == 'none') for p in S).items()))
