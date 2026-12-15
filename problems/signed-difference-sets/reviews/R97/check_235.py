import csv, glob, os, collections, sys
SP = r"C:/Users/Vinci/AppData/Local/Temp/claude/7d6ab96a881d70e9/6f845d3f-8ffe-4353-8bfd-98b0300a1666/scratchpad"
WT = r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
a = {r["id"]: r for r in csv.DictReader(open(SP + "/inst_6bc1c23_parent.csv", encoding="utf-8", newline=""))}
b = {r["id"]: r for r in csv.DictReader(open(SP + "/inst_6bc1c23.csv", encoding="utf-8", newline=""))}
ch = [i for i in b if (a[i]["status"], a[i]["lean"]) != (b[i]["status"], b[i]["lean"])]
print("rows changed in 6bc1c23:", len(ch), collections.Counter((a[i]["status"], b[i]["status"]) for i in ch))
where = {}
for p in glob.glob(WT + "/scratch/solutions-draft/rows-*.tsv") + [WT + "/scratch/solutions-draft/unplaced.tsv"]:
    n = os.path.basename(p)
    if n.startswith("rows-Z"): continue
    for l in open(p, encoding="utf-8"):
        if l.strip() and not l.startswith("id\t"): where[l.split("\t")[0].strip()] = n
c = collections.Counter(where.get(i, "TAGGED/other") for i in ch)
for k, v in sorted(c.items()): print("  ", k, v)
cur = {r["id"]: r for r in csv.DictReader(open(WT + "/instances.csv", encoding="utf-8", newline=""))}
print([ (i, where.get(i), cur[i]["solution"]) for i in ch if where.get(i) in (None, "unplaced.tsv")])
