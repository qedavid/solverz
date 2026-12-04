"""G9: Gordon 2021 (arXiv 2007.07292) Table 4, the 6 open (v, k, 3) DS with k <= 10^10, read from the PDF text,
as SDS(v, k, 3, G) for every abelian G of order v (invariant factors), minus groups ds.json decides:
(4761,120,3) is No on [4761] and [23,207] there, (64681,441,3) is No. Validation rows: the existing (15,7,3), (45,12,3)."""
import itertools
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from common import invariant_factors, prime_powers  # noqa: E402

TABLE4 = [(4761, 120), (64681, 441), (1840051, 2350), (3 ** 4 * 19391 * 116341, 740406),
          (5 ** 2 * 251 * 397 * 463 * 4159, 3793567), (3 * 5 * 23 * 103 ** 2 * 137 * 223 ** 2 * 1123, 289842739)]
DECIDED = {(4761, "4761"), (4761, "23,207"), (64681, "64681")}


def partitions(e, m=None):
    m = e if m is None else m
    if e == 0:
        yield []
        return
    for i in range(min(e, m), 0, -1):
        for rest in partitions(e - i, i):
            yield [i] + rest


def abelian_groups(v):
    per = [[[p ** a for a in part] for part in partitions(e)] for p, e in
           [(p, round(math.log(q, p))) for p, q in prime_powers(v)]]
    for combo in itertools.product(*per):
        yield invariant_factors([x for c in combo for x in c])


rows = [("DS(15,7,3,[15])", "SDS(15,7,3,[15])", "exists"), ("DS(45,12,3,[3,15])", "SDS(45,12,3,[3,15])", "exists")]
for v, k in TABLE4:
    assert k * (k - 1) == 3 * (v - 1)
    for ms in abelian_groups(v):
        g = ",".join(map(str, ms))
        if (v, g) in DECIDED:
            continue
        rows.append((f"DS({v},{k},3,[{g}])", f"SDS({v},{k},3,[{g}])", "open"))
with open(os.path.join(HERE, "rows.tsv"), "w", encoding="utf-8") as f:
    f.write("id\tkey\tstatus\n")
    for r in rows:
        f.write("\t".join(r) + "\n")
print(len(rows))
