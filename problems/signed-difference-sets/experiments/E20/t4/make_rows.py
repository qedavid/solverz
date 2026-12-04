"""ds.json -> rows.tsv: DS(v,k,lam,G) as SDS(v,k,lam,G) (Statement.lean: a DS is an SDS with no -1 entries).
Status: Yes/All exists, Open open; No skipped. exists first, then open by v."""
import collections
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from dsstream import stream  # noqa: E402

EXIST = {"Yes", "All"}
out = {"exists": [], "open": []}
cnt = collections.Counter()
for v, k, lam, ms, st in stream():
    cnt[st] += 1
    assert math.prod(ms) == v and k * (k - 1) == lam * (v - 1), (v, k, lam, ms)
    c = "exists" if st in EXIST else "open" if st == "Open" else None
    if c:
        key = f"SDS({v},{k},{lam},[{','.join(map(str, ms))}])"
        out[c].append((v, f"DS({v},{k},{lam},[{','.join(map(str, ms))}])", key, c, st))
with open(os.path.join(HERE, "rows.tsv"), "w", encoding="utf-8") as f:
    f.write("id\tkey\tstatus\tgordon\n")
    for c in ("exists", "open"):
        for r in sorted(out[c], key=lambda r: r[0]):
            f.write("\t".join(r[1:]) + "\n")
print(dict(cnt), {c: len(v) for c, v in out.items()})
