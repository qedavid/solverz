"""python compare_t4.py: open DS entries behind t5's killed fold keys, against t4/t4h's direct kills.
Writes t5/new_vs_t4.tsv (DS id, v-range class, fold key, rules) and prints counts per class and per rule."""
import collections
import os

HERE = os.path.dirname(os.path.abspath(__file__))
STAGE2 = os.path.dirname(HERE)
T4_VMAX = 100_000  # t4 pass A row bound
OPEN = "Open"


def kills(target):
    """{row id: [rules]} for KILL rows on open entries."""
    out = collections.defaultdict(list)
    d = os.path.join(STAGE2, target, "out")
    if not os.path.isdir(d):
        return out
    for fn in sorted(os.listdir(d)):
        for line in open(os.path.join(d, fn), encoding="utf-8"):
            if line.startswith("#") or not line.strip():
                continue
            p = line.rstrip("\n").split("\t")
            if len(p) >= 3 and p[2] == "KILL" and p[1] == "open":
                out[p[0]].append(fn[:-4])
    return out


t5 = kills("t5")
t4 = kills("t4")
for k, v in kills("t4h").items():
    t4[k] += v
fold = {}
for line in open(os.path.join(HERE, "fold_map.tsv"), encoding="utf-8"):
    q, src = line.rstrip("\n").split("\t")
    fold[q] = src.split()
cls, by_rule, rows = collections.Counter(), collections.Counter(), []
for q, rules in t5.items():
    for e in fold[q]:
        ds, st = e.rsplit(":", 1)
        if st != OPEN:
            continue
        v = int(ds[3:].split(",")[0])
        c = "also_t4" if ds in t4 else ("new_v<=1e5" if v <= T4_VMAX else "new_v>1e5")
        cls[c] += 1
        if c != "also_t4":
            for r in set(rules):
                by_rule[(c, r)] += 1
            rows.append((v, ds, c, q, ",".join(sorted(set(rules)))))
rows.sort()
with open(os.path.join(HERE, "new_vs_t4.tsv"), "w", encoding="utf-8") as f:
    f.write("ds\tclass\tfold_key\trules\n")
    for _, ds, c, q, r in rows:
        f.write(f"{ds}\t{c}\t{q}\t{r}\n")
print("t5 killed keys:", len(t5), "open DS entries behind them:", sum(cls.values()), dict(cls))
for (c, r), n in sorted(by_rule.items()):
    print(f"  {c:12s} {r:8s} {n}")
print("smallest new:", [(ds, r) for _, ds, c, _, r in rows[:10]])
