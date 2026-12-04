"""Every case-II task of the ideator (tasks2.txt) redone by bf.search (no A7 code); compared with out2.txt.
Engine FOUND with no constant-mod-p vector here would be an engine/encoding error; engine NONE with one here is
allowed only through A7's extra demands (C4), and is listed."""
import re, collections
from common_ref import rows
from bf import search
R = rows(); st = collections.Counter(); odd = []
eng = {}
for ln in open("../../ideator/tanshort/out2.txt"):
    f = ln.split()
    eng[(f[0], f[1])] = "NONE" if " NONE" in ln else "FOUND" if " FOUND" in ln else "CUT"
for ln in open("../../ideator/tanshort/tasks2.txt"):
    i, r, gm, p, res = ln.split(); x = R[i]
    try:
        out = search(x["v"], x["k"], x["lam"], int(r), int(gm), int(p), cap=2_000_000); mine = "C" if out["const_mod_p"] else "0"
    except RuntimeError:
        mine = "cap"
    e = eng.get((i, r), "MISSING"); st[(e, mine)] += 1
    if (e == "FOUND" and mine == "0") or (e == "NONE" and mine == "C"): odd.append((i, r, gm, p, e, mine))
print(st); print("disagreements:", odd[:30], len(odd))
