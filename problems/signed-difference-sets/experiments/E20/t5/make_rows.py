"""DS fold: DS(v,k,lam) in G = Z2 x H (an invariant factor d = 2 mod 4) => SDS(H, k - lam, 0) (checked on every
listed DS with v <= 3000 by verify_fold.py). rows.tsv: the distinct SDS(v/2, n, 0, H) keys from ds.json's Yes/All
(exists: a rule firing there is wrong) and Open entries; fold_map.tsv: key -> the DS entries that fold to it."""
import collections
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from common import invariant_factors  # noqa: E402
from dsstream import stream  # noqa: E402

EXIST = {"Yes", "All"}
st = {}
src = collections.defaultdict(list)
for v, k, lam, ms, s in stream():
    if s not in EXIST and s != "Open":
        continue
    i = next((j for j, d in enumerate(ms) if d % 4 == 2), None)
    if i is None:
        continue
    H = invariant_factors(ms[:i] + [ms[i] // 2] + ms[i + 1:])
    key = f"SDS({v // 2},{k - lam},0,[{','.join(map(str, H))}])"
    c = "exists" if s in EXIST else "open"
    st[key] = "exists" if c == "exists" or st.get(key) == "exists" else "open"
    src[key].append(f"DS({v},{k},{lam},[{','.join(map(str, ms))}]):{s}")
order = sorted(st, key=lambda q: (st[q] != "exists", int(q[4:].split(",")[0])))
with open(os.path.join(HERE, "rows.tsv"), "w", encoding="utf-8") as f:
    f.write("id\tkey\tstatus\n")
    for q in order:
        f.write(f"{q}\t{q}\t{st[q]}\n")
with open(os.path.join(HERE, "fold_map.tsv"), "w", encoding="utf-8") as f:
    for q in order:
        f.write(f"{q}\t{' '.join(src[q])}\n")
c = collections.Counter(st.values())
nopen = sum(len(src[q]) for q in st if st[q] == "open")
print(dict(c), "open DS entries behind the open keys:", nopen)
