"""Cross-tab: join verdict vs mine, by stratum and |U|; disagreements first. Usage: python analyze.py <ind out tsv> [strata tsv]"""
import sys, math, collections
R = r"problems/signed-difference-sets/scratch/library/coverage/join/results.tsv"
J = {l.split("\t")[0]: l.split("\t") for l in open(R).read().splitlines()[1:]}
strata = {}
if len(sys.argv) > 2:
    for l in open(sys.argv[2]).read().splitlines()[1:]:
        p = l.split("\t"); strata[p[0]] = p[2]
def cat(reason):
    for k, v in (("no contraction", "contraction"), ("no channel", "single"), ("partial", "partial"), ("join empty", "join")):
        if reason.startswith(k): return v
    return reason
rows = [l.split("\t") for l in open(sys.argv[1]).read().splitlines() if l.strip()]
tab = collections.Counter(); dis = []
for p in rows:
    j = J[p[0]]; nU = math.prod(int(x) for x in j[3].split("x"))
    size = "U>=16" if nU >= 16 else "U<16"
    st = strata.get(p[0], cat(j[6]) if j[5] == "none" else j[5])
    mine = p[2]
    tab[(st, size, j[5], mine)] += 1
    if (j[5] == "none" and mine == "exists") or (j[5] == "exists" and mine == "none") or mine == "error":
        dis.append(p)
print("DISAGREEMENTS / ERRORS:", len(dis))
for d in dis: print("  ", d[:5])
for k, v in sorted(tab.items()): print(k, v)
print("total", len(rows), "decided by me", sum(1 for p in rows if p[2] in ("none", "exists")))
