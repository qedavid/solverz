import sys, csv, time
sys.path.insert(0, r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/refuter/r4q")
from grp import *
want = sys.argv[1]  # 'new38' | 'exists' | 'opengcd1'
R = rows()
kall = list(csv.DictReader(open(R4 + "/b-index-q/kills-all.tsv", encoding="utf-8"), delimiter="\t"))
new38 = {r["id"] for r in kall if r["in oz Lean rows"] == "" and "Q-L0" in r["rule"]}
out = open(f"l0-{want}.tsv", "w")
t0 = time.time()
for r in R:
    v, k, lam, ds = parse(r["key"])
    if want == "new38" and r["id"] not in new38: continue
    if want == "exists" and r["status"] != "exists": continue
    if want == "opengcd1" and r["status"] != "open": continue
    if v > 1200: continue
    res = l0(v, k, lam, ds)
    if res is None: continue
    out.write(f"{r['id']}\t{r['key']}\t{r['status']}\t{int(res[0] > 0)}\t{res}\n"); out.flush()
print("done", time.time() - t0)
