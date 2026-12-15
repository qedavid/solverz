"""Finding 5 table: every none row with |U| >= 16 (sample + the rest), my verdict by |U| and the join's reason."""
import math, collections, os
R = r"problems/signed-difference-sets/scratch/library/coverage/join/results.tsv"
J = {l.split("\t")[0]: l.split("\t") for l in open(R).read().splitlines()[1:]}
def nU(rid): return math.prod(int(x) for x in J[rid][3].split("x"))
def cat(reason):
    for k, v in (("no contraction", "contraction"), ("no channel", "single"), ("partial", "partial"), ("join empty", "join")):
        if reason.startswith(k): return v
best = {}
rank = {"none": 3, "exists": 3, "undecided": 1, "error": 0}
for fn in ("sample_ind10.tsv", "allbig_ind11.tsv", "allbig_ind12b.tsv", "retry_ind12.tsv", "nothm_ind.tsv", "nothm_levels_ind.tsv", "allsmall_ind12.tsv", "allsmall_ind12b.tsv"):
    if not os.path.exists(fn): continue
    for l in open(fn).read().splitlines():
        p = l.split("\t")
        if len(p) < 4: continue
        r = rank.get(p[2], 0)
        if p[0] not in best or r > best[p[0]][0]: best[p[0]] = (r, p[2], fn)
big = [rid for rid in J if J[rid][5] == "none" and nU(rid) >= 16]
small = [rid for rid in J if J[rid][5] == "none" and nU(rid) < 16]
for label, rows in (("|U| >= 16", big), ("|U| < 16", small)):
    tab = collections.defaultdict(collections.Counter)
    for rid in rows:
        st = best.get(rid, (0, "not run", ""))[1]
        tab[nU(rid)][st] += 1
    print(f"\n### none rows with {label}: {len(rows)}")
    print("| \|U\| | rows | my none | my exists | undecided | not run |"); print("|---|---|---|---|---|---|")
    tot = collections.Counter()
    for u in sorted(tab):
        c = tab[u]; tot.update(c)
        print(f"| {u} | {sum(c.values())} | {c['none']} | {c['exists']} | {c['undecided'] + c['error']} | {c['not run']} |")
    print(f"| **all** | **{sum(tot.values())}** | **{tot['none']}** | **{tot['exists']}** | **{tot['undecided'] + tot['error']}** | **{tot['not run']}** |")
    byreason = collections.defaultdict(collections.Counter)
    for rid in rows: byreason[cat(J[rid][6])][best.get(rid, (0, "not run", ""))[1]] += 1
    print("by the join's reason:", {k: dict(v) for k, v in byreason.items()})
    und = [rid for rid in rows if best.get(rid, (0, "not run"))[1] in ("undecided", "error")]
    print("undecided:", " ".join(f"{r}({nU(r)})" for r in und))
