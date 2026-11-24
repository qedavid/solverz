from d_rows import *
from collections import Counter
c = Counter()
for r in rows:
    if r["status"] != "none":
        continue
    x = run(r)
    if not x or x[0] != "D":
        continue
    ks = [y for y in x[1] if y[4]]
    if not ks:
        continue
    c["empty-cands" if any(not y[5] for y in ks) else "table-lookup"] += 1
print(c)
