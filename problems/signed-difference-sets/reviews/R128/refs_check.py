"""Recompute the recorded sizes of cases.tsv from the raw records (main-folder scratch) with refs.py's own readers."""
import csv, json, os, sys
sys.path.insert(0, os.path.abspath("../../experiments/E34"))
import refs as R
S = r"F:\WIN_DATA\Documents\Coding\solverz\problems\signed-difference-sets\scratch"
st = R.records(os.path.join(S, "ideator", "2026-11-15-structure", "eng", "*.jsonl"))
jo = R.records(os.path.join(S, "library", "coverage", "join", "out", "*.jsonl"))
bad = 0; n = 0
for r in csv.DictReader(open("../../experiments/E34/cases.tsv", encoding="utf-8"), delimiter="\t"):
    pool = st if r["source"] == "structure" else jo
    cand = [(f, x) for f, x in pool.get(r["id"], []) if x.get("status") == "none"]
    allsz = set()
    for f, x in cand:
        sz, co = (R.sizes_structure if r["source"] == "structure" else R.sizes_join)(x)
        allsz.add((co, json.dumps(sz, sort_keys=True)))
    n += 1
    mine = (int(r["contr"]) if r["contr"] not in ("-", "None") else None, json.dumps(json.loads(r["lists"]), sort_keys=True))
    flag = "" if mine in allsz else "  <-- NOT AMONG RECORDS"
    if flag: bad += 1
    if len(allsz) > 1 or flag: print(r["id"], r["source"], "tsv:", mine, "records:", sorted(allsz, key=str), flag)
print(n, "rows,", bad, "not reproduced")
