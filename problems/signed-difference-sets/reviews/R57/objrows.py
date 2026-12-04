"""Does any killed row (tasks.txt) have a known set in objects/? Compares (v, k, lam, invariant factors)."""
import os, sys, re
sys.path.insert(0, ".")
from prep_util import inv
OBJ = sys.argv[1]
objs = {}
for fn in os.listdir(OBJ):
    if not fn.endswith(".txt"): continue
    g, par = open(os.path.join(OBJ, fn)).readline().split()[:2]
    shape = [int(x.lstrip("C")) for x in g.split("x")]
    v, k, lam = [int(x) for x in par.strip("()").split(",")]
    objs.setdefault((v, k, lam, tuple(inv(shape))), []).append(fn)
kills = {}
for l in open("tasks.txt"):
    pass
import csv
WT = sys.argv[2]
hits = 0
for r in csv.DictReader(open(f"{WT}/scratch/p17/kills.tsv", encoding="utf-8"), delimiter="\t"):
    m = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", r["key"])
    key = (int(m[1]), int(m[2]), int(m[3]), tuple(inv([int(x) for x in m[4].split(",")])))
    # also the complement-type twins are separate rows; only exact matches matter
    if key in objs:
        hits += 1; print("KNOWN SET FOR KILLED ROW", r["id"], r["key"], objs[key])
print(len(objs), "object keys;", hits, "killed rows with a known set")
