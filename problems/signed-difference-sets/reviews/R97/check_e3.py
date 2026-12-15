"""Independent check: every proposal row is Open in Gordon's sds.json at e3bf810 (local clone)."""
import csv, glob, json, os, collections
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
D = os.path.join(WT, "scratch", "solutions-draft")
g = json.load(open(os.path.join(WT, "scratch", "data", "gordon", "sds.json"), encoding="utf-8"))
inst = {r["id"]: r for r in csv.DictReader(open(os.path.join(WT, "instances.csv"), encoding="utf-8", newline=""))}
bad = 0
for p in sorted(glob.glob(os.path.join(D, "rows-*.tsv"))):
    n = os.path.basename(p)
    if n.startswith("rows-Z"):
        continue
    ids = [l.split("\t")[0].strip() for l in open(p, encoding="utf-8") if l.strip() and not l.startswith("id\t")]
    c = collections.Counter()
    for i in ids:
        k = inst[i]["key"]
        e = g.get(k)
        st = e["status"] if e else "MISSING"
        c[st] += 1
        if st != "Open":
            bad += 1
            print("NOT OPEN at e3bf810:", n, i, k, st, e.get("comment") if e else None)
    print(n, dict(c))
print("bad:", bad, "keys in gordon:", len(g), "instances:", len(inst))
