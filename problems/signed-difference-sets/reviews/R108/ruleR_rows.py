# G3RRows rows (rule R, Lean) and which reach-scan rule files kill them.
import csv, glob, os, re, sys
ROOT = sys.argv[1]
inst = {r["id"]: r for r in csv.DictReader(open(os.path.join(ROOT, "instances.csv"), encoding="utf-8"))}
rrows = [i for i, r in inst.items() if "G3RRows" in (r["lean"] or "")]
kills = {}
for f in glob.glob(os.path.join(ROOT, "papers/P2/data/reach-scan/matrix/*.tsv")):
    rule = os.path.basename(f).split(".")[0]
    for ln in open(f, encoding="utf-8"):
        c = ln.rstrip("\n").split("\t")
        if len(c) >= 3 and c[2] == "KILL": kills.setdefault(c[0], set()).add(rule)
def v_of(i): return int(re.match(r"SDS\((\d+),", inst[i]["key"]).group(1))
for i in sorted(rrows, key=lambda i: (v_of(i), int(i[1:])))[:12]:
    print(i, inst[i]["key"], inst[i]["status"], sorted(kills.get(i, [])))
print("G3RRows rows:", len(rrows), "; not killed by any reach-scan file:", sum(1 for i in rrows if i not in kills))
