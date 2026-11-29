"""Independent check of t2/rows.tsv against cwm.json; improper CW on Open rows; GPW odd-order bound."""
import json, re, sys, collections
SRC = sys.argv[1]; ROWS = sys.argv[2]
d = json.load(open(SRC, encoding="utf-8"))
st = {}
for k, v in d.items():
    m = re.fullmatch(r"CW\((\d+),(\d+)\)", k); st[(int(m[1]), int(m[2]))] = v["status"]
rows = {}
for line in open(ROWS, encoding="utf-8"):
    if line.startswith("id\t"): continue
    rid, key, s, g = line.rstrip("\n").split("\t")
    rows[rid] = (key, s, g)
print("rows", len(rows), "json", len(st))
bad = 0
for (n, s), status in st.items():
    rid = f"CW({n},{s})"
    if rid not in rows: continue
    key, c, g = rows[rid]
    if key != f"SDS({n},{s*s},0,[{n}])" or g != status: bad += 1; print("BAD", rid, rows[rid], status)
print("mismatch", bad)
# Open rows with an existing CW(d,s), d a proper divisor (improper CW => SDS exists)
imp = [(n, s) for (n, s), x in st.items() if x == "Open" and any(st.get((dd, s)) in ("Yes", "All") for dd in range(1, n) if n % dd == 0)]
print("Open but improper exists:", len(imp), imp[:10])
# rows with s*s > n?
print("s^2>n entries:", sum(1 for (n, s) in st if s*s > n), " s^2==n:", [(n,s,x) for (n,s),x in st.items() if s*s==n][:5])
# all s values present per n?
ns = collections.defaultdict(set)
for (n, s) in st: ns[n].add(s)
print("n range", min(ns), max(ns), "s set sizes", collections.Counter(len(v) for v in ns.values()).most_common(5))
print("missing (n,s) with s^2<=n, n<=1000, s<=19:", sum(1 for n in range(2, 1001) for s in range(2, 20) if s*s <= n and (n, s) not in st))
