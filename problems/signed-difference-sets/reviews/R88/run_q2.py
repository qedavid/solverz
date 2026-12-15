import sys, csv, time
sys.path.insert(0, r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/refuter/r4q")
from q2 import *
kall = {r["id"]: r for r in csv.DictReader(open(R4 + "/b-index-q/kills-all.tsv", encoding="utf-8"), delimiter="\t")}
q2 = {r["id"]: r for r in csv.DictReader(open(R4 + "/b-index-q/kills-Q2.tsv", encoding="utf-8"), delimiter="\t")}
R = {r["id"]: r for r in rows()}
which = sys.argv[1]
ids = [i for i, r in kall.items() if r["rule"] == "Q2" and r["in oz Lean rows"] == ""] if which == "q2new" else which.split(",")
out = open(f"q2-{which if len(which) < 20 else 'list'}.tsv", "w")
for i in ids:
    t0 = time.time(); v, k, lam, ds = parse(R[i]["key"]); q = q2[i]
    Po, r = int(q["|P|"]), int(q["index r"])
    if q["source"] == "R":
        kill, info = False, []
        for p in primes_of(v):
            if mults_R(G(ds).e, v, k - lam, p) is None: continue
            kk, ii = q2_row(v, k, lam, ds, Po, r, "R", p); info += ii; kill = kill or kk
    else:
        kill, info = q2_row(v, k, lam, ds, Po, r)
    out.write(f"{i}\t{R[i]['key']}\t{int(kill)}\t{time.time()-t0:.1f}\t{str(info[-3:])[:250]}\n"); out.flush()
