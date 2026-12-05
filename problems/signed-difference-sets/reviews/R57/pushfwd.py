"""Consistency: a C3 vector on H' pushes forward to every quotient H of H' (same demands with c = v/|H|). For each
killed row and its NONE quotient H, look for an engine FOUND line on some H' of the same row with H a quotient of H'
(would contradict the NONE). Usage: python pushfwd.py <WT p17 dir>"""
import collections, math, sys
def factor(n):
    out, p = {}, 2
    while p * p <= n:
        while n % p == 0: out[p] = out.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out
def pparts(shape):
    d = {}
    for m in shape:
        for p, e in factor(m).items(): d.setdefault(p, []).append(e)
    return {p: sorted(es, reverse=True) for p, es in d.items()}
def is_quotient(H, G):
    hp, gp = pparts(H), pparts(G)
    return all(len(es) <= len(gp.get(p, [])) and all(a <= b for a, b in zip(es, gp.get(p, []))) for p, es in hp.items())
P17 = sys.argv[1]
kills = {l.split()[0]: [int(x) for x in l.split()[10].split(",")] for l in open("tasks.txt")}
found, cut = collections.defaultdict(set), collections.defaultdict(set)
for fn in ["scan.out", "lat_all.out"]:
    for l in open(f"{P17}/{fn}", encoding="utf-8"):
        t = l.split()
        if len(t) > 3 and t[0] in kills:
            (found if "FOUND" in l else cut)[t[0]].add(t[2])
bad = 0
for i, H in kills.items():
    for Hs in found[i]:
        Hp = [int(x) for x in Hs.strip("[]").split(",")]
        if math.prod(Hp) > math.prod(H) and is_quotient(H, Hp):
            bad += 1; print("CONTRADICTION?", i, "NONE on", H, "FOUND on", Hp)
print(sum(len(v) for v in found.values()), "FOUND (row, H') on killed rows;", bad, "above the NONE quotient")
