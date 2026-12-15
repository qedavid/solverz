"""Independent recount of labels E and E' (F5) from data/open/searches.tsv and data/census/open.tsv."""
import csv, collections, re, sys
D = "papers/P2/data/"
open_ids = {r["id"] for r in csv.DictReader(open(D + "census/open.tsv", encoding="utf-8"), delimiter="\t")}
recs = collections.defaultdict(list)
for r in csv.DictReader(open(D + "open/searches.tsv", encoding="utf-8"), delimiter="\t"):
    recs[r["id"]].append(r)
print("open cases", len(open_ids), "with records", len(open_ids & set(recs)))
kinds = collections.Counter(r["kind"] for rs in recs.values() for r in rs); print(kinds)
exh = {i: [r for r in recs[i] if r["kind"] == "exhaustive"] for i in open_ids if any(r["kind"] == "exhaustive" for r in recs[i])}
print("E or E'", len(exh))
red = collections.Counter(r["reduction"] for rs in exh.values() for r in rs)
for k, v in red.most_common(): print(f"{v:5d}  {k[:150]}")
# my rule: a reduction is backed if it names Lean, a published theorem (Tan Thm), or a claim id; "as the source it
# checks" inherits the reduction of the record it re-checks (same case), so it is neutral
def backed(s):
    return bool(re.search(r"\(Lean|\(published\)|Tan Thm|\bC\d+", s))
cls = collections.Counter(); neutral_only = []
for i, rs in exh.items():
    reds = [r["reduction"] for r in rs]
    if any(backed(s) for s in reds): cls["E"] += 1
    elif all(s == "as the source it checks" for s in reds): cls["only-recheck"] += 1; neutral_only.append(i)
    else: cls["E'"] += 1
print(cls, neutral_only[:5])
pat = collections.Counter(tuple(sorted(set(r["reduction"] for r in rs))) for i, rs in exh.items() if not any(backed(r["reduction"]) for r in rs))
for k, v in pat.most_common(): print(v, k)
m2 = [i for i, rs in exh.items() if any("M2" in r["reduction"] for r in rs)]
other = [i for i in m2 if any(backed(r["reduction"]) and "M2" not in r["reduction"] for r in exh[i])]
print("cases with an M2 record", len(m2), "of them with another backed record", len(other))
print([r["search"] + " | " + r["engine"][:80] + " | " + r["why"][:80] for r in exh[m2[0]] if "M2" in r["reduction"]] if m2 else "")
import math
keys = {r["id"]: r["key"] for r in csv.DictReader(open(D + "census/open.tsv", encoding="utf-8"), delimiter="\t")}
def cop(i):
    v, k, l = map(int, re.match(r"SDS\((-?\d+),(-?\d+),(-?\d+)", keys[i]).groups()); return math.gcd(v, k - l) == 1
eprime = [i for i, rs in exh.items() if not any(backed(r["reduction"]) for r in rs)]
print("E' coprime", sum(cop(i) for i in eprime), "E coprime", sum(cop(i) for i in exh if i not in eprime))
