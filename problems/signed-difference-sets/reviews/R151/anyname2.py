"""For each any-name hit: release first_public, the earlier theorem's file, sorry/axiom in it, root import, table status."""
import csv, sys, json, re, io, collections
sys.path.insert(0, ".")
import leanidx as L
sys.stdout.reconfigure(encoding="utf-8")
rel = {(r["gordon_key"] or r["set_file"][5:-4]): r for r in csv.DictReader(open(sys.argv[1], encoding="utf-8"))}
hits = json.load(open("anyname-out.json"))
seen, cache = set(), {}
rows = []
for key, date, c, ourdate, relthm, name, st in hits:
    if key in seen: continue
    seen.add(key)
    if c not in cache:
        files = L.lean_files(c)
        t, d = L.index(files)
        root = files.get(f"{L.PROB}/lean/SignedDifferenceSets.lean", "")
        tab = {x["key"]: x for x in csv.DictReader(io.StringIO(L.git("show", f"{c}:{L.PROB}/instances.csv")))}
        cache[c] = (files, t, root, tab)
    files, t, root, tab = cache[c]
    path = t[name][0][0]
    mod = path.split("/lean/")[1][:-5].replace("/", ".")
    text = L.strip(files[path])
    imported = re.search(r"^\s*(public )?import " + re.escape(mod) + r"\s*$", root, re.M) is not None
    r = rel[key]
    rows.append((key, r["first_public"][:30], r["first_public_date"], date, name.split("SignedDifferenceSets.")[1], mod,
                 "sorry" if "sorry" in text else "", "axiom" if re.search(r"^\s*axiom ", text, re.M) else "",
                 "imported" if imported else "not-imported", tab.get(key, {}).get("status")))
for x in sorted(rows, key=lambda x: (x[1], x[0])): print(" | ".join(map(str, x)))
print(collections.Counter((x[1][:12], x[6], x[8]) for x in rows))
