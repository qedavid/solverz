"""Own recomputation of our first public record per release row, and of the rule's first_public; compare to cases.csv."""
import csv, sys, io, re, json, collections
sys.path.insert(0, ".")
import leanidx as L
rel = list(csv.DictReader(open(sys.argv[1], encoding="utf-8")))
census = {r["key"]: r for r in csv.DictReader(open("in/cases.tsv", encoding="utf-8"), delimiter="\t")}
jv = {r["key"]: r["first_version"] for r in csv.DictReader(open("in/johnson-v1.1.tsv", encoding="utf-8"), delimiter="\t")}
lit = {r["id"]: r["year"] for r in csv.DictReader(open("in/literature.tsv", encoding="utf-8"), delimiter="\t")}
pushes = []
for b in ("origin/main", "origin/solve/signed-difference-sets"):
    for ln in L.git("reflog", "show", "--date=iso", "--format=%H|%gd|%gs", f"refs/remotes/{b}").splitlines():
        h, sel, msg = ln.split("|")
        if msg == "update by push":
            pushes.append((re.search(r"@\{(.+?)\}", sel).group(1), h, b))
pushes.sort()
todo = []
for r in rel:
    key = r["gordon_key"] or r["set_file"][5:-4]
    ms = [int(x[1:]) for x in r["group"].split(" x ")]
    todo.append((key, r["lean_theorem"], ms, int(r["k"]), int(r["lambda"]), r["answer"]))
found, wrong_first = {}, {}
last_tree, t, d = None, {}, {}
for when, h, b in pushes:
    tab = L.git("show", f"{h}:{L.PROB}/instances.csv")
    status = {x["key"]: x["status"] for x in csv.DictReader(io.StringIO(tab))} if tab.startswith("id,") else {}
    tree = L.git("rev-parse", f"{h}:{L.PROB}/lean").strip()
    if tree != last_tree:
        t, d = L.index(L.lean_files(h)) if tree and "fatal" not in tree else ({}, {})
        last_tree = tree
    n0 = len(found)
    for key, th, ms, k, lam, ans in todo:
        if key in found:
            continue
        w = L.states(t, d, th, ms, k, lam, ans) if t else None
        if status.get(key) == ans:
            found[key] = (when[:10], h[:8], b, "table" + ("+lean" if w == "" else ""))
        elif w == "":
            found[key] = (when[:10], h[:8], b, "lean")
        elif w is not None and key not in wrong_first:
            wrong_first[key] = (when[:10], h[:8], w)
    print(when, h[:8], b, len(t), "theorems;", len(found) - n0, "new", flush=True)
json.dump({"found": found, "wrong_first": wrong_first}, open("fp-out.json", "w"))
