"""Curve cases (dim >= 3 or common component): print the linear system; auto-close those forcing q = square or even."""
import json, itertools
exec(open("exact.py").read().split("def main")[0])
tc = [(p, c) for p, c, d in json.load(open("../signed-lehmer/curves.json"))]
reps = {}
for e in itertools.product((-1, 0, 1), repeat=9):
    if any(e): reps.setdefault(canon(e), e)
NM = ["q", "X", "Y", "A", "B"]
def show(r): return " + ".join(f"{x}{NM[k]}" for k, x in enumerate(r[:5]) if x) + (f" + {r[5]}" if r[5] else "") + " = 0"
openc = []
for pat, c in tc:
    rows, piv, inc = rref(lam_rows(reps[pat], c))
    S = [show(r) for r in rows]
    zero = {NM[k] for r, k in zip(rows, piv) if sum(1 for x in r[:5] if x) == 1 and r[5] == 0}
    if {"Y", "B"} <= zero or "X" in zero:
        continue  # q = X^2 = A^2 (square) or q = 4Y^2 (even): no prime
    openc.append((pat, c)); print(pat, c, " ; ".join(S))
print("open curve cases:", len(openc), "classes:", sorted({p for p, _ in openc}))
