import sys, csv, time
sys.path.insert(0, r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/refuter/r4q")
from dp import *
which = sys.argv[1]
kall = list(csv.DictReader(open(R4 + "/b-index-q/kills-all.tsv", encoding="utf-8"), delimiter="\t"))
kq = {r["id"]: r for r in csv.DictReader(open(R4 + "/b-index-q/kills-Q.tsv", encoding="utf-8"), delimiter="\t")}
R = {r["id"]: r for r in rows()}
if which == "sign96":
    ids = [r["id"] for r in kall if r["in oz Lean rows"] == "" and ("Q-L1" in r["rule"] or "Q-L2" in r["rule"])]
elif which == "exists":
    ids = [i for i, r in R.items() if r["status"] == "exists"]
else:
    ids = which.split(",")
out = open(f"dp-{which if len(which) < 20 else 'list'}.tsv", "w"); t0 = time.time()
for i in ids:
    v, k, lam, ds = parse(R[i]["key"])
    q = kq.get(i)
    src = q["source"] if q else "G"
    orders = {int(q["|P|"])} if q and which != "exists" else {pp for pp in range(2, v + 1) if v % pp == 0 and len(primes_of(pp)) == 1}
    res = None
    if src == "R":
        for p in primes_of(v):
            r2 = row_test(v, k, lam, ds, orders, "R", True, p)
            if r2 and not isinstance(r2, str): res = (r2 if res is None else res + r2)
    else:
        res = row_test(v, k, lam, ds, orders, "G", True)
    if res is None or isinstance(res, str):
        out.write(f"{i}\t{R[i]['key']}\t{R[i]['status']}\tNA\t{res}\n"); continue
    kill = any(x[6] or x[7] is False for x in res)
    unk = any(x[7] is None and not x[6] for x in res)
    out.write(f"{i}\t{R[i]['key']}\t{R[i]['status']}\t{int(kill)}\t{src}\t" + ";".join(str(x) for x in res if x[6] or x[7] is False)[:300] + "\n"); out.flush()
print("done", time.time() - t0)
