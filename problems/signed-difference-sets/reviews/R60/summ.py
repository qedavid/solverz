"""group verdicts: group = (id, first label field); KILL = all NONE, lift = some FOUND, cut otherwise"""
import sys
from collections import defaultdict
jobs = defaultdict(int); res = defaultdict(list)
for l in open(sys.argv[1], encoding="utf-8"):
    a = l.split(";")
    if len(a) > 2: jobs[(a[0], a[1].split("|")[0])] += 1
for l in open(sys.argv[2], encoding="utf-8"):
    a = l.rstrip("\n").split("\t")
    if len(a) > 3: res[(a[0], a[1].split("|")[0])].append(a[2])
cnt = defaultdict(int); kills = []
for g, nj in jobs.items():
    st = res.get(g, [])
    if "FOUND" in st: v = "lift"
    elif len(st) < nj: v = "pending"
    elif all(s == "NONE" for s in st): v = "KILL"; kills.append(g)
    else: v = "cut"
    cnt[v] += 1
print(dict(cnt), "rows", len({g[0] for g in jobs}))
for g in kills: print("KILL", g)
