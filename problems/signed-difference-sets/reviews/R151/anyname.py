"""Does ANY theorem (any name) at an earlier push state a release row's case before our credited date?"""
import csv, sys, json, re, collections
sys.path.insert(0, ".")
import leanidx as L
sys.stdout.reconfigure(encoding="utf-8")
rel = list(csv.DictReader(open(sys.argv[1], encoding="utf-8")))
found = json.load(open("fp-out.json"))["found"]
TREES = [("2026-11-07", "b6ebdc97"), ("2026-11-19", "b6867622"), ("2026-11-30", "3a39ca8c")]
def stated(commit):
    t, d = L.index(L.lean_files(commit))
    out = {}
    for name, lst in t.items():
        st = lst[0][1]
        if "HasSDS" not in st:
            continue
        if "∈" in st:
            m = re.search(r"∈\s+([A-Za-z_][\w.']*)", st)
            ln = L.resolve(d, name.rsplit(".", 1)[0], m.group(1)) if m else None
            if not ln:
                continue
            neg = "¬" in st
            for e in L.list_entries(d, ln):
                out.setdefault((neg, tuple(L.primary(e[1])), e[2], e[3]), (name, st[:160]))
        else:
            p = L.parse_single(st)
            if isinstance(p, str):
                continue
            neg, ms, k, lam = p
            out.setdefault((neg, tuple(L.primary(ms)), k, lam), (name, st[:160]))
    return out
hits = []
for date, c in TREES:
    S = stated(c)
    print(date, c, len(S), "stated cases", flush=True)
    for r in rel:
        key = r["gordon_key"] or r["set_file"][5:-4]
        if found[key][0] <= date:
            continue
        ms = [int(x[1:]) for x in r["group"].split(" x ")]
        cand = (r["answer"] == "none", tuple(L.primary(ms)), int(r["k"]), int(r["lambda"]))
        if cand in S:
            hits.append((key, date, c, found[key][0], r["lean_theorem"], S[cand][0], S[cand][1]))
json.dump(hits, open("anyname-out.json", "w"))
seen = set()
for h in hits:
    if h[0] in seen: continue
    seen.add(h[0]); print(h)
print(len(seen), "rows stated earlier under another name")
