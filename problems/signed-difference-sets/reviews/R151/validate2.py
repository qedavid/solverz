import csv, sys
sys.path.insert(0, ".")
import leanidx as L
rows = list(csv.DictReader(open(sys.argv[1], encoding="utf-8")))
t, d = L.index(L.lean_files("20ac8eed"))
for r in rows:
    ms = [int(x[1:]) for x in r["group"].split(" x ")]
    k, lam = int(r["k"]), int(r["lambda"])
    for tag, pk, pl, pm, pa in (("k+1", k + 1, lam, ms, r["answer"]), ("lam+1", k, lam + 1, ms, r["answer"]), ("x2", k, lam, ms + [2], r["answer"]),
                           ("flip", k, lam, ms, "exists" if r["answer"] == "none" else "none")):
        if L.states(t, d, r["lean_theorem"], pm, pk, pl, pa) == "":
            print(tag, r["gordon_key"], r["lean_theorem"], "∈" in t[r["lean_theorem"]][0][1])
