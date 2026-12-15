import json, re, sys
sys.path.insert(0, sys.argv[3]); from hits import hits
d = json.load(open(sys.argv[1], encoding="utf-8")); st = {}
for k, v in d.items():
    m = re.fullmatch(r"CW\((\d+),(\d+)\)", k); st[(int(m[1]), int(m[2]))] = v["status"]
H, T = hits(sys.argv[2])
print("hits", len(H))
imp = [(n, s) for (n, s), x in st.items() if x == "Open" and any(st.get((dd, s)) in ("Yes", "All") for dd in range(1, n) if n % dd == 0)]
bad = [(n, s, H[f"CW({n},{s})"]) for n, s in imp if f"CW({n},{s})" in H]
print("hits on Open rows where an improper CW exists:", len(bad))
for b in bad[:20]: print(b[0], b[1], [(r, e[:80]) for r, e in b[2]])
# also report which divisor
for n, s in imp[:5]: print(n, s, [(dd, st.get((dd, s))) for dd in range(1, n) if n % dd == 0 and st.get((dd, s)) in ("Yes","All")])
