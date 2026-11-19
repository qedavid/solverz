"""Summary of indep89 verdicts on the 162 kills: per row verdict, P agreement with kills.tsv, max Gram error, exact."""
import re
rows = {l.split()[0]: l.split() for l in open("tasks.txt")}
res = {}
for fn in ["kills_lat_a.out", "kills_lat_b.out", "kills_box.out"]:
    for l in open(fn):
        t = l.split(); i = t[0]
        v = "NONE" if " NONE " in l else ("FOUND" if "FOUND" in l else ("CUT" if " CUT " in l else "?"))
        P = int(re.search(r" P=(\d+)", l).group(1)); err = float(re.search(r"gserr=([\d.e+-]+)", l).group(1))
        nodes = int(re.search(r"nodes=(\d+)", l).group(1))
        res[i] = (v, P, err, nodes, fn)
exact = {}
for fn in ["exact_sample.out", "exact_rest.out"]:
    try:
        for l in open(fn):
            t = l.split(); exact[t[0]] = t[-1] if "exact" in l else t[-1]
    except FileNotFoundError: pass
missing = [i for i in rows if i not in res]
nonnone = [(i, res[i][0]) for i in res if res[i][0] != "NONE"]
pdiff = [(i, res[i][1], rows[i][12]) for i in res if str(res[i][1]) != rows[i][12]]
print(len(res), "rows with a verdict;", sum(1 for i in res if res[i][0] == "NONE"), "NONE; missing", missing[:20], "; not NONE", nonnone)
print("P disagreements with kills.tsv:", pdiff)
print("max Gram backward error:", max(r[2] for r in res.values()))
ex = {i: v for i, v in exact.items()}
print("exact:", len(ex), "rows;", sum(1 for v in ex.values() if v == "NONE"), "exact NONE; other", [(i, v) for i, v in ex.items() if v != "NONE"])
print("total nodes:", sum(r[3] for r in res.values()))
