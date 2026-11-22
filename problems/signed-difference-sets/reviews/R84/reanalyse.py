"""analyse.py redone with case II keyed by (id, r, p) (out2 lines carry `mod<p>=`); lists rows whose DEAD/open
status or case-II status changes against dichotomy.tsv."""
import csv, re
T = "../../ideator/tanshort/"
st = lambda ln: "NONE" if " NONE" in ln else "FOUND" if " FOUND" in ln else "CUT"
r1 = {(ln.split()[0], ln.split()[1]): st(ln) for ln in open(T + "out1.txt") if ln.strip()}
r2 = {}
for ln in open(T + "out2.txt"):
    f = ln.split(); m = re.search(r"mod(\d+)=", ln); r2[(f[0], f[1], m[1])] = st(ln)
old = {r["id"]: r for r in csv.DictReader(open(T + "dichotomy.tsv"), delimiter="\t")}
dead, c2empty = set(), {}
for pr in csv.DictReader(open(T + "pairs.tsv"), delimiter="\t"):
    i, p, r, e = pr["id"], pr["p"], pr["r"], int(pr["e"])
    a = r1.get((i, f"{p},{r}"), "MISSING"); b = "IMPOSSIBLE" if e < 2 else r2.get((i, r, p), "MISSING")
    if a == "NONE" and b in ("NONE", "IMPOSSIBLE"): dead.add(i)
    if b in ("NONE", "IMPOSSIBLE"): c2empty.setdefault(i, []).append((p, r, a))
olddead = {i for i, r in old.items() if r["verdict"] == "DEAD"}
print("dead now", len(dead), "before", len(olddead), "new:", sorted(dead - olddead), "lost:", sorted(olddead - dead))
grpC = "N33684 N33685 N39764 N39765 N63551 N48039 N25734 N69576 N69577 N69578 N69579 N69736 N69737 N69738 N69739 N51340 N51355 N51433".split()
for i in grpC: print(i, "caseII-empty pairs (p, r, caseI):", c2empty.get(i))
