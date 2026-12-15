"""Validate leanidx on the snapshot: every release row states its case; perturbed rows do not."""
import csv, sys, collections, random
sys.path.insert(0, ".")
import leanidx as L
rows = list(csv.DictReader(open(sys.argv[1], encoding="utf-8")))
t, d = L.index(L.lean_files("20ac8eed"))
bad, badp = collections.Counter(), 0
ex = {}
for r in rows:
    ms = [int(x[1:]) for x in r["group"].split(" x ")]
    k, lam = int(r["k"]), int(r["lambda"])
    w = L.states(t, d, r["lean_theorem"], ms, k, lam, r["answer"])
    if w != "":
        bad[str(w)[:40]] += 1; ex.setdefault(str(w)[:40], r["lean_theorem"])
    # perturbations: k+1, lam+1, group changed (one extra factor 2), flipped answer
    for pk, pl, pm, pa in ((k + 1, lam, ms, r["answer"]), (k, lam + 1, ms, r["answer"]), (k, lam, ms + [2], r["answer"]),
                           (k, lam, ms, "exists" if r["answer"] == "none" else "none")):
        if L.states(t, d, r["lean_theorem"], pm, pk, pl, pa) == "":
            badp += 1
print(len(rows), "rows; not stating:", sum(bad.values()), bad.most_common(10), list(ex.items())[:5])
print("perturbed accepted:", badp)
