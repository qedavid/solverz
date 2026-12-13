"""R157: independent recount of Johnson v1.0/v1.1/v1.2 from the raw CSVs (data only) against johnson-v1.2.tsv."""
import csv, sys, re
from collections import Counter
from pathlib import Path
P = Path(sys.argv[1])  # problem folder
V12 = P / "scratch/johnson-v12/raw/sds-2026-11-v1.2"
V11 = P / "scratch/johnson/raw/data/sds-2026-11-v1.1"
V10 = P / "scratch/johnson-v10/raw/sds-2026-11"
TSV = P / "papers/P2/data/census/johnson-v1.2.tsv"
KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")

def factor(m):
    out, d = {}, 2
    while d * d <= m:
        while m % d == 0:
            out[d] = out.get(d, 0) + 1; m //= d
        d += 1
    if m > 1: out[m] = out.get(m, 0) + 1
    return out

def norm(key):
    v, k, l, ms = KEY.fullmatch(key).groups()
    # invariant factors: per prime, exponents sorted; combine elementwise from the largest
    per = {}
    for m in map(int, ms.split(",")):
        for p, e in factor(m).items():
            per.setdefault(p, []).append(e)
    r = max((len(x) for x in per.values()), default=0)
    inv = [1] * r
    for p, es in per.items():
        es = sorted(es)  # ascending
        for i, e in enumerate(es):
            inv[r - len(es) + i] *= p ** e
    return f"SDS({v},{k},{l},[{','.join(map(str, inv or [1]))}])"

def rd(path):
    return list(csv.DictReader(path.open(encoding="utf-8")))

c12, c11, c10 = rd(V12 / "classification.csv"), rd(V11 / "classification.csv"), rd(V10 / "classification.csv")
print("rows", len(c12), len(c11), len(c10))
print("v1.2 verdicts", Counter(r["verdict"] for r in c12))
print("v1.1 verdicts", Counter(r["verdict"] for r in c11))
print("v1.0 verdicts", Counter(r["verdict"] for r in c10))
print("v1.2 columns", list(c12[0].keys()))
print("v1.1 columns", list(c11[0].keys()))
print("v1.0 columns", list(c10[0].keys()))
MAP = {"set": "exists", "no set": "none", "open": "open", "none": "none"}
v12 = {}
for r in c12:
    nk = norm(r["key"]); assert nk not in v12; v12[nk] = r
v11 = {norm(r["key"]): MAP[r["verdict"]] for r in c11}
v10 = {norm(r["key"]): MAP[r["verdict"]] for r in c10}
print("non-normal keys v12/v11/v10:", sum(norm(r["key"]) != r["key"] for r in c12), sum(norm(r["key"]) != r["key"] for r in c11), sum(norm(r["key"]) != r["key"] for r in c10))
print("key sets: v11==v12", set(v11) == set(v12), "v10<=v12", set(v10) <= set(v12))
trans = Counter((v10.get(k, "-"), v11[k], MAP[r["verdict"]]) for k, r in v12.items())
for t, n in sorted(trans.items()): print("v1.0,v1.1,v1.2", t, n)
ex = {r["key"]: r["status"] for r in rd(V12 / "exclusion-checks.csv")}
ex11 = {r["key"]: r["status"] for r in rd(V11 / "exclusion-checks.csv")}
print("v1.2 exclusion status", Counter(ex.values()))
print("v1.1 exclusion status", Counter(ex11.values()))
print("v1.2 tier among no set", Counter(r["tier"] for r in c12 if r["verdict"] == "no set"))
# my derivation
REPLAY = {"closed form", "bounded programme from the key", "search from the key", "certificate in the bundle"}
mine = {}
for k, r in v12.items():
    vd = MAP[r["verdict"]]
    if vd == "exists": ev = "set-verified"
    elif vd == "open": ev = ""
    elif r["tier"] == "lean": ev = "lean"
    elif ex.get(r["key"]) in REPLAY: ev = "replay"
    elif ex.get(r["key"]) == "sketched criterion only": ev = "sketch"
    elif ex.get(r["key"]) == "needs the repository": ev = "claim"
    else: ev = "??" + str(ex.get(r["key"]))
    fv = "" if vd == "open" else ("v1.0" if v10.get(k) == vd else "v1.1" if v11[k] == vd else "v1.2")
    mine[k] = (vd, ev, fv)
der = {r["key"]: (r["verdict"], r["evidence"], r["first_version"]) for r in csv.DictReader(TSV.open(encoding="utf-8"), delimiter="\t")}
print("derived == mine:", der == mine, "diffs:", sum(der.get(k) != v for k, v in mine.items()))
print("mine by (verdict, evidence)", Counter((a, b) for a, b, c in mine.values()))
print("mine by (verdict, first)", Counter((a, c) for a, b, c in mine.values()))
# the 89 new: evidence
new = [k for k, (a, b, c) in mine.items() if c == "v1.2"]
print("new in v1.2", len(new), Counter(mine[k][1] for k in new))
# sketches in v1.1 -> v1.2
sk = [k for k, s in ex11.items() if s == "sketched criterion only"]
print("v1.1 sketches", len(sk), "-> v1.2 status", Counter(ex.get(k) for k in sk))
