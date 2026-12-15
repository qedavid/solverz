"""Lean files deleted or renamed inside a push's history: did any state a release row before its credited date?"""
import csv, sys, json, re
sys.path.insert(0, ".")
import leanidx as L
sys.stdout.reconfigure(encoding="utf-8")
rel = list(csv.DictReader(open(sys.argv[1], encoding="utf-8")))
found = json.load(open("fp-out.json"))["found"]
P = f"{L.PROB}/lean"
for date, tip, prev in (("2026-11-07", "b6ebdc97", "d7df481c"), ("2026-11-19", "b6867622", "56d27302"),
                        ("2026-11-30", "3a39ca8c", "b6867622"), ("2026-12-04", "ef1a05f5", "3a39ca8c")):
    files = {}
    log = L.git("log", "--diff-filter=DR", "--name-status", "--format=@%H", tip, "--not", prev, "--", P)
    c = None
    for ln in log.splitlines():
        if ln.startswith("@"): c = ln[1:]; continue
        parts = ln.split("\t")
        if len(parts) >= 2 and parts[1].endswith(".lean"):
            files[f"{c[:8]}:{parts[1]}"] = L.git("show", f"{c}^:{parts[1]}")
    t, d = L.index(files)
    S = {}
    for name, lst in t.items():
        st = lst[0][1]
        if "HasSDS" not in st or "∈" in st: continue
        p = L.parse_single(st)
        if isinstance(p, str): continue
        S.setdefault((p[0], tuple(L.primary(p[1])), p[2], p[3]), (name, lst[0][0]))
    n = 0
    for r in rel:
        key = r["gordon_key"] or r["set_file"][5:-4]
        ms = [int(x[1:]) for x in r["group"].split(" x ")]
        cand = (r["answer"] == "none", tuple(L.primary(ms)), int(r["k"]), int(r["lambda"]))
        if cand in S and found[key][0] > date:
            n += 1; print(" ", key, found[key][0], r["first_public"][:25], S[cand])
    print(date, tip, len(files), "deleted/renamed files,", len(S), "single-case statements,", n, "earlier rows")
