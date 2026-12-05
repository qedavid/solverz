"""Rule check: earliest of our record (fp-out.json) and every census claim of the same answer; vs cases.csv."""
import csv, sys, json, collections
rel = list(csv.DictReader(open(sys.argv[1], encoding="utf-8")))
census = {r["key"]: r for r in csv.DictReader(open("in/cases.tsv", encoding="utf-8"), delimiter="\t")}
jv = {r["key"]: r["first_version"] for r in csv.DictReader(open("in/johnson-v1.1.tsv", encoding="utf-8"), delimiter="\t")}
lit = {r["id"]: r["year"] for r in csv.DictReader(open("in/literature.tsv", encoding="utf-8"), delimiter="\t")}
ours_tsv = {r["key"]: r for r in csv.DictReader(open("in/our-records.tsv", encoding="utf-8"), delimiter="\t")}
o = json.load(open("fp-out.json"))
found, wrong = o["found"], o["wrong_first"]
DATE = {"gordon-v1.2": "2026-04-24", "masselot": "2026-08-12", "he-wu": "2026-08-24", "gokanakonda": "2026-09-13",
        "gordon-v2.0": "2026-11-12", "proofxiv-a": "2026-11-16", "proofxiv-b": "2026-11-19", "4ndrxxs": "2026-11-28"}
JD = {"v1.0": "2026-11-25", "v1.1": "2026-11-29"}
BEFORE_OURS = ["literature", "gordon-v1.2", "masselot", "he-wu", "gokanakonda"]  # same day: these first
ORDER = BEFORE_OURS + ["ours", "gordon-v2.0", "proofxiv-a", "proofxiv-b", "johnson", "4ndrxxs"]
def src_of(fp):
    if fp.startswith("Schneider"): return "ours"
    if fp == "this dataset": return "this"
    for k, s in (("Gokanakonda", "gokanakonda"), ("Johnson", "johnson"), ("Masselot", "masselot"), ("4ndrxxs", "4ndrxxs"),
                 ("La Jolla", "gordon-v2.0"), ("3cd746a4", "proofxiv-a"), ("d2f7c98f", "proofxiv-b")):
        if k in fp: return s
    return "literature"
mism = collections.Counter(); ex = collections.defaultdict(list)
moved = collections.Counter()
for r in rel:
    key = r["gordon_key"] or r["set_file"][5:-4]
    recs = []
    c = census.get(key) if r["gordon_key"] else None
    if c:
        for cl in filter(None, c["claims"].split(";")):
            s, verdict = cl.split(":")[:2]
            if verdict != r["answer"]: continue
            dt = JD[jv[key]] if s == "johnson" else DATE.get(s)
            recs.append((dt, ORDER.index(s), s))
        if c["id"] in lit:
            recs.append((lit[c["id"]], 0, "literature"))
    if key in found:
        recs.append((found[key][0], ORDER.index("ours"), "ours"))
    best = min(recs) if recs else ("", 99, "this")
    got = (src_of(r["first_public"]), r["first_public_date"])
    want = (best[2], best[0])
    if got != want:
        mism[(want[0], got[0])] += 1; ex[(want[0], got[0])].append((key, want[1], got[1]))
    # moved: release vs census winner
    if c and (c["first_public"], c["first_public_date"]) != (got[0] if got[0] != "ours" else "ours", got[1]):
        moved[(c["first_public"], got[0])] += 1
    if key in ours_tsv and key in found and ours_tsv[key]["date"] != found[key][0]:
        mism[("ours.py-date-differs", "")] += 1; ex[("ours.py-date-differs", "")].append((key, found[key][0], ours_tsv[key]["date"]))
print("mismatches (want, got):", dict(mism))
for k, v in ex.items(): print(k, v[:6])
print("moved vs census (census src, release src):", dict(moved))
print("theorem name present earlier but not stating the case:", len(wrong))
w2 = [(k, v) for k, v in wrong.items() if k in found and v[0] <= found[k][0]]
print(" of which at or before our credited date:", len(w2), w2[:8])
print("ours.py keys missing in mine:", [k for k in ours_tsv if k not in found][:5], "mine missing in ours.py:", sum(1 for k in found if k not in ours_tsv))
