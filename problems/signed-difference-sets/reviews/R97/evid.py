import csv, glob, os, re, collections, sys
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
inst = {r["id"]: r for r in csv.DictReader(open(WT + "/instances.csv", encoding="utf-8", newline=""))}
only = sys.argv[1:] 
for p in sorted(glob.glob(WT + "/scratch/solutions-draft/rows-*.tsv")):
    n = os.path.basename(p)
    if n.startswith("rows-Z"): continue
    if only and not any(o in n for o in only): continue
    ids = [l.split("\t")[0].strip() for l in open(p, encoding="utf-8") if l.strip() and not l.startswith("id\t")]
    c = collections.Counter(); ex = {}
    for i in ids:
        e = inst[i]["evidence"]
        k = re.sub(r"\d+", "#", e)[:int(os.environ.get("W", "95"))]
        c[k] += 1; ex.setdefault(k, i)
    print("==", n, len(ids))
    for k, v in c.most_common(int(os.environ.get("TOP", "8"))): print("   %4d %s | %s" % (v, ex[k], k))
