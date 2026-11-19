"""For each Lean certificate (v,k,lam, H = Z_{rp} x prod Z_ks): every table row with the same (v,k,lam)
whose group has H as a quotient is killed by the same certificate. Exists rows there would refute;
open rows not in the settle list are missed kills."""
import csv, re, math
from collections import defaultdict
from rowparse import parse_all, PROB

def factor(n):
    f = {}; d = 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def partitions(ms):
    """prime -> sorted (desc) exponent list of the cyclic factors' prime powers."""
    P = defaultdict(list)
    for m in ms:
        for q, e in factor(m).items(): P[q].append(e)
    return {q: sorted(v, reverse=True) for q, v in P.items()}

def is_quotient(Hms, Gms):
    PH, PG = partitions(Hms), partitions(Gms)
    for q, eh in PH.items():
        eg = PG.get(q, [])
        if len(eh) > len(eg): return False
        if any(a > b for a, b in zip(eh, eg)): return False
    return True

rows = parse_all()
inst = list(csv.DictReader(open(PROB + "/instances.csv", encoding="utf-8")))
byparam = defaultdict(list)
for I in inst:
    m = re.match(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]*)\]\)", I["key"])
    if not m: continue
    byparam[(int(m.group(1)), int(m.group(2)), int(m.group(3)))].append((I["id"], [int(t) for t in m.group(4).split(",")], I["status"]))
lean = {"N%d" % r["id"] for r in rows}
from collections import Counter
st = Counter(I["status"] for I in inst); print("statuses", dict(st))
hits = Counter(); extra = []
for r in rows:
    v = math.prod(r["w_ms"]); H = [r["r"] * r["p"]] + r["ks"]
    for (iid, ms, status) in byparam[(v, r["w_k"], r["w_lam"])]:
        if is_quotient(H, ms):
            hits[status] += 1
            if status != "open" or iid not in lean: extra.append((r["id"], iid, ms, status))
print("same-(v,k,lam) rows with the certificate's quotient, by status:", dict(hits))
extra = sorted({(a, b, tuple(c), d) for a, b, c, d in extra})
for e in extra: print("EXTRA", e)
print("distinct extra open rows:", sorted({b for a, b, c, d in extra if d == "open"}))
print("distinct extra none rows:", len({b for a, b, c, d in extra if d == "none"}))
# sanity: is_quotient on known cases
assert is_quotient([16], [2, 2, 16]) and not is_quotient([16], [8, 8]) and is_quotient([4, 4], [12, 12]) and not is_quotient([2, 2], [4])
