"""Rebuild checked.tsv: the 38 set rows (exact check) + every row my engine tried, one line per (row, method),
the best outcome kept when a row was run twice with the same method (none/exists > undecided > error)."""
import os
from collections import Counter
J = r"problems/signed-difference-sets/scratch/library/coverage/join/results.tsv"
join = {l.split("\t")[0]: l.split("\t") for l in open(J, encoding="utf-8").read().splitlines()[1:]}
THM = "ind (C10 + Thm 3.4 channel lists; join by columns of V, or by levels of a subgroup chain of U)"
FREE = "ind --nothm (C10 + every channel solution, no Thm 3.4; join by columns or levels)"
SOURCES = [("sample/sample_ind10.tsv", THM), ("sample/exists_ind.tsv", THM), ("sample/exists_ind10.tsv", THM), ("sample/exists_big_ind12.tsv", THM),
           ("sample/allbig_ind11.tsv", THM), ("sample/allbig_ind12b.tsv", THM), ("sample/retry_ind12.tsv", THM),
           ("sample/allsmall_ind12.tsv", THM), ("sample/allsmall_ind12b.tsv", THM), ("sample/nothm_ind.tsv", FREE), ("sample/nothm_levels_ind.tsv", FREE)]
rank = {"none": 3, "exists": 3, "undecided": 1}
best = {}
for fn, method in SOURCES:
    if not os.path.exists(fn): continue
    for l in open(fn).read().splitlines():
        p = l.split("\t")
        if len(p) < 4: continue
        key = (p[0], method); r = rank.get(p[2], 0)
        if key not in best or r > best[key][0]: best[key] = (r, p[2], p[3], os.path.basename(fn))
out = ["id\tkey\tjoin_verdict\tmy_verdict\tmethod"]
for l in open("sets/check_sets.out").read().splitlines():
    if " PASS " in l:
        rid, key = l.split()[:2]
        out.append(f"{rid}\t{key}\texists\texists\tset check: exact integer DD^(-1) = n + lam G at all v shifts (sets/check_sets.py)")
for (rid, method) in sorted(best, key=lambda k: (int(k[0][1:]), k[1])):
    r, st, reason, fn = best[(rid, method)]
    jr = join[rid]
    mine = st if st in ("none", "exists") else "undecided"
    out.append(f"{rid}\t{jr[1]}\t{jr[5]} ({jr[6]})\t{mine} ({reason})\t{method} [{fn}]")
open("checked.tsv", "w").write("\n".join(out) + "\n")
c = Counter((l.split("\t")[2].split(" ")[0], l.split("\t")[3].split(" ")[0], "free" if "--nothm" in l else ("set" if "set check" in l else "thm")) for l in out[1:])
for k, v in sorted(c.items()): print(k, v)
rows = {l.split("\t")[0] for l in out[1:]}
print("distinct rows", len(rows))
