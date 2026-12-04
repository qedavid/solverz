import pickle, sys, collections
recs = pickle.load(open("ds_recs.pkl", "rb"))
T4 = sys.argv[1]
want = {}
for v, k, lam, ms, s in recs:
    if s in ("Yes", "All", "Open"):
        g = ",".join(map(str, ms)); want[f"DS({v},{k},{lam},[{g}])"] = (f"SDS({v},{k},{lam},[{g}])", "exists" if s != "Open" else "open", s, v)
for fn in ("rows_all.tsv", "rows.tsv"):
    got = {}
    for line in open(f"{T4}/{fn}", encoding="utf-8"):
        if line.startswith("id\t"): continue
        rid, key, st, g = line.rstrip("\n").split("\t"); got[rid] = (key, st, g)
    sub = {r: w for r, w in want.items() if fn == "rows_all.tsv" or w[3] <= 100000}
    miss = [r for r in sub if r not in got]; extra = [r for r in got if r not in sub]
    diff = [r for r in got if r in sub and got[r] != sub[r][:3]]
    print(fn, len(got), "expected", len(sub), "missing", len(miss), "extra", len(extra), "diff", len(diff), miss[:3], extra[:3], diff[:3])
