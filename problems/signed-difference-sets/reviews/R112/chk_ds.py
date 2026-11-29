"""Independent parse of ds.json (json.load): status counts, group-list form, G_rep, compare t4 rows."""
import json, re, sys, collections, math, pickle
d = json.load(open(sys.argv[1], encoding="utf-8"))
K = re.compile(r"DS\((\d+),(\d+),(\d+),\[([\d, ]+)\]\)")
recs = []; forms = collections.Counter(); grep = 0; badpar = 0
for key, val in d.items():
    m = K.fullmatch(key); v, k, lam = int(m[1]), int(m[2]), int(m[3]); ms = [int(x) for x in m[4].replace(" ", "").split(",")]
    s = val["status"]; recs.append((v, k, lam, tuple(ms), s))
    inv = all(ms[i+1] % ms[i] == 0 for i in range(len(ms)-1)); forms[inv] += 1
    if "G_rep" in val: grep += 1
    if math.prod(ms) != v or k*(k-1) != lam*(v-1): badpar += 1
print(len(d), collections.Counter(r[4] for r in recs), "invariant-factor form:", forms, "G_rep entries:", grep, "bad params:", badpar)
pickle.dump(recs, open("ds_recs.pkl", "wb"))
ex = [key for key, val in d.items() if "G_rep" in val][:3]
for e in ex: print(e, d[e].get("G_rep"), d[e]["status"])
nonif = [r for r in recs if not all(r[3][i+1] % r[3][i] == 0 for i in range(len(r[3])-1))][:5]
print("non-IF examples", nonif)
print("k>v/2:", sum(1 for r in recs if 2*r[1] > r[0]), " max v:", max(r[0] for r in recs))
