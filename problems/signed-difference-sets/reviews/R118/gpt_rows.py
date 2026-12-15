"""Recompute the GPT paper's row categories from Gordon v1.2 / v2.0 and match against instances.csv."""
import csv, json, re, sys
from collections import Counter, defaultdict
from pathlib import Path

PROB = Path(sys.argv[1])
V12 = Path(sys.argv[2])
V20 = Path(sys.argv[3])
OUT = PROB / "scratch/r-proofxiv/gpt_rows.tsv"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]*)\]\)")

def parse(key):
    m = KEY.fullmatch(key)
    return int(m[1]), int(m[2]), int(m[3]), tuple(int(x) for x in m[4].split(","))

t12 = json.loads(V12.read_text(encoding="utf-8"))
t20 = json.loads(V20.read_text(encoding="utf-8"))
inst = {r["key"]: r for r in csv.DictReader(open(PROB / "instances.csv", encoding="utf-8"))}
print("v2.0 statuses", Counter(x["status"] for x in t20.values()))
print("keys only in v2.0", [k for k in t20 if k not in t12][:10], "only in v1.2", [k for k in t12 if k not in t20][:10])

cats = defaultdict(list)
for key, e in t20.items():
    if e["status"] != "Open":
        continue
    v, k, lam, fs = parse(key)
    if (v - lam) % 2 == 0:
        continue
    d = v - k
    open12 = t12.get(key, {}).get("status") == "Open"
    if d * (d - 1) < v - 1:
        cats["strict_d>=3" if d >= 3 else "strict_d<=2"].append(key)
    elif v == 343 and k == 324:
        cats["eq343"].append(key)
    elif key == "SDS(99,88,52,[99])":
        cats["c99"].append(key)
    if not open12:
        cats["not_open_in_v12"].append(key)

with OUT.open("w", encoding="utf-8", newline="") as f:
    w = csv.writer(f, delimiter="\t", lineterminator="\n")
    w.writerow(["cat", "id", "key", "v_par", "our_status", "our_evidence", "our_solution"])
    for c in ["strict_d>=3", "eq343", "c99", "strict_d<=2"]:
        rows = cats[c]
        trip = {parse(k)[:3] for k in rows}
        st = Counter(inst[k]["status"] if k in inst else "MISSING" for k in rows)
        vp = Counter("v odd" if parse(k)[0] % 2 else "v even" for k in rows)
        orders = {parse(k)[0] for k in rows}
        print(c, len(rows), "triples", len(trip), "orders", len(orders), min(orders) if orders else None, max(orders) if orders else None, dict(st), dict(vp))
        for k in rows:
            r = inst.get(k, {})
            w.writerow([c, r.get("id", ""), k, parse(k)[0] % 2, r.get("status", "MISSING"), r.get("evidence", ""), r.get("solution", "")])
print("not open in v1.2:", len(cats["not_open_in_v12"]))
