"""Mirror validation: broken leaves, periods and rows must be refused."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import mirror as M

W = Path(sys.argv[1])
rd = W / "lean/SignedDifferenceSets/ModQSplitRows"
rep = []
v, k, lam, q, r, npairs, rows = M.check_row(rd, "N60164", rep)
Dp = M.lean_defs((rd / "N60164/Part00.lean").read_text(encoding="utf-8"))
ys, xs, P = M.parse_leaf(Dp["l0000000000"][1])
acc = [rows["r%da" % i] for i in reversed(range(10))]
print("as given:", M.leaf_ok(q, r, P, 1048576, acc, ys, xs)[0])
print("xs+1:", M.leaf_ok(q, r, P, 1048576, acc, ys, xs + 1))
print("ys+1:", M.leaf_ok(q, r, P, 1048576, acc, ys + 1, xs))
acc2 = [rows["r%da" % i] for i in reversed(range(9))] + [rows["r0b"]]
print("other branch rows:", M.leaf_ok(q, r, P, 1048576, acc2, ys, xs))
acc3 = [list(x) for x in acc]
acc3[0][3] = (acc3[0][3] + 1) % q
print("one row entry changed:", M.leaf_ok(q, r, P, 1048576, acc3, ys, xs))
D = M.lean_defs((rd / "N60164/Data.lean").read_text(encoding="utf-8"))
labs = M.lit(D["labs"][1])
f0 = M.lit(D["f0"][1])
per, T = M.periods(q, f0, v, labs, r)
print("periods const:", all(all(x == 0 for x in p[1:]) for p in per), "X^v=1:", T == [1] + [0] * (len(f0) - 1))
f0b = list(f0); f0b[0] = (f0b[0] + 1) % q
per, T = M.periods(q, f0b, v, labs, r)
print("f changed -> periods const:", all(all(x == 0 for x in p[1:]) for p in per), "X^v=1:", T == [1] + [0] * (len(f0) - 1))
