"""Shared row data: instances.csv and every round's results (read only)."""
import csv, re, os
from collections import defaultdict

WT = r"problems/signed-difference-sets"
SC = r"problems/signed-difference-sets/scratch"
ID8 = SC + "/ideator"
KEY_RE = re.compile(r"SDS\((-?\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")

def parse_key(key):
    m = KEY_RE.match(key.replace(" ", ""))
    v, k, lam = int(m.group(1)), int(m.group(2)), int(m.group(3))
    shape = tuple(int(x) for x in m.group(4).split(","))
    return v, k, lam, shape

def instances():
    out = {}
    with open(WT + "/instances.csv", newline="", encoding="utf-8") as f:
        for r in csv.DictReader(f):
            v, k, lam, shape = parse_key(r["key"])
            out[r["id"]] = dict(id=r["id"], key=r["key"], v=v, k=k, lam=lam, shape=shape, status=r["status"])
    return out

RESULT_FILES = {
    "join": SC + "/library/coverage/join/results.tsv",
    "ant": ID8 + "/2026-11-15-ant/results.tsv",
    "search": ID8 + "/2026-11-15-search/results.tsv",
    "search2": ID8 + "/2026-11-15-search/results2.tsv",
    "structure": ID8 + "/2026-11-15-structure/results.tsv",
    "constructions": ID8 + "/2026-11-15-constructions/results.tsv",
    "transfer-a": ID8 + "/2026-11-15-transfer-a/results.tsv",
    "transfer-b": ID8 + "/2026-11-15-transfer-b/results.tsv",
    "transfer-c": ID8 + "/2026-11-15-transfer-c/results.tsv",
}

def norm_outcome(o):
    o = o.strip().lower()
    if o in ("none",): return "none"
    if o in ("set", "exists", "found"): return "set"
    return o

def results():
    """round -> {id: (outcome, idea, row dict)}"""
    res = {}
    for rnd, path in RESULT_FILES.items():
        d = {}
        if not os.path.exists(path):
            continue
        with open(path, newline="", encoding="utf-8") as f:
            rd = csv.DictReader(f, delimiter="\t")
            for r in rd:
                rid = r.get("id") or r.get("row")
                out = r.get("outcome") or r.get("status") or ""
                d[rid] = (norm_outcome(out), r.get("idea", r.get("reason", "")), r)
        res[rnd] = d
    return res

def by_row(res):
    t = defaultdict(dict)
    for rnd, d in res.items():
        for rid, (o, idea, r) in d.items():
            t[rid][rnd] = (o, idea)
    return t
