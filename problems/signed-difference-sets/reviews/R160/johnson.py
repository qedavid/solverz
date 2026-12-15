"""F13: Johnson's dataset on the cases settled here; from data/cases.tsv (claims cell source:verdict:evidence)."""
import csv, collections
rows = list(csv.DictReader(open("papers/P2/data/cases.tsv", encoding="utf-8"), delimiter="\t"))
ours = [r for r in rows if r["census"] == "ours"]
print("settled here", len(ours), collections.Counter(r["status"] for r in ours))
ev = collections.Counter(); jo = []; verd = collections.Counter()
for r in ours:
    cl = [c.split(":") for c in r["claims"].split(";") if c]
    j = [c for c in cl if c[0] == "johnson"]
    for c in j: verd[(c[1], c[2] if len(c) > 2 else "")] += 1
    j = [c for c in j if c[1] in ("exists", "none")]
    if j: jo.append((r, j))
print("johnson verdicts on ours", verd)
print("johnson decides", len(jo))
print("with lean", sum(any(len(c) > 2 and c[2] == "lean" for c in j) for r, j in jo))
print("ours first among them", sum(r["first_public"] == "ours" for r, j in jo), "ours first overall", sum(r["first_public"] == "ours" for r in ours))
print("disagreements", sum(any(c[1] != r["status"] for c in j) for r, j in jo))
fp = collections.Counter(r["first_public"] for r, j in jo); print(fp.most_common(8))
print("ours first, not in johnson", [ (r["id"], r["key"]) for r in ours if r["first_public"] == "ours" and r["id"] not in {x["id"] for x, _ in jo}][:15])
