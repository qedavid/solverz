"""Control: the 77 certificates' distinct weight vectors applied to every `exists` row of instances.csv, on every
Ma quotient H = Z_{p^j} x K (j >= 1, K any quotient of the p'-part with p^i = -1 mod exp K, or K = 1), b = floor(v_p(n)/2) >= 1,
both signs of s. A kill there would contradict a known set (or flag a bad database entry)."""
import csv, re, math, itertools
from functools import lru_cache
from collections import defaultdict
from rowparse import parse_all, PROB
from check_quotients import factor, partitions

def maxMarked(c, y): return c if (c - y) % 2 == 0 else c - 1

@lru_cache(maxsize=None)
def min_row(wt, p, q, c, dmax):
    w0, w1, w2, w3, wA, wM = wt; worst = None
    for cls in range(q):
        vals = [y for y in range(-c, c + 1) if (y - cls) % q == 0]
        for t in itertools.combinations_with_replacement(vals, p):
            S, T = sum(t), sum(y * y for y in t)
            if p * T - S * S > dmax: continue
            row = w0 + w1 * S + w2 * S * S + sum(w3 * y * y + wA * abs(y) - wM * maxMarked(c, y) for y in t)
            if worst is None or row < worst: worst = row
            if worst < 0: return worst
    return worst

def dominated_parts(exps):
    """all partitions (as sorted exponent lists) dominated part-wise by exps (desc)."""
    res = set()
    for choice in itertools.product(*[range(e + 1) for e in exps]):
        res.add(tuple(sorted([x for x in choice if x > 0], reverse=True)))
    return res

def self_conj(p, m):
    if m == 1: return True
    x = p % m
    for i in range(1, m + 1):
        if x == m - 1: return True
        x = x * p % m
    return False

rows = parse_all()
W = defaultdict(set)
for r in rows: W[r["p"]].add(tuple(r["wt"]))
print({p: len(v) for p, v in W.items()}, "distinct weight vectors per p")
tries = kills = refused_types = 0; quots = 0
for I in csv.DictReader(open(PROB + "/instances.csv", encoding="utf-8")):
    if I["status"] != "exists": continue
    m = re.match(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]*)\]\)", I["key"])
    v, k, lam = int(m.group(1)), int(m.group(2)), int(m.group(3)); ms = [int(t) for t in m.group(4).split(",")]
    n = k - lam; s2 = k + lam * (v - 1)
    s = math.isqrt(s2)
    if s * s != s2 or n <= 0: continue
    PG = partitions(ms)
    for p in factor(n):
        b = factor(n)[p] // 2
        if b < 1 or p not in PG or p not in W: continue
        others = [q for q in PG if q != p]
        Kchoices = [dominated_parts(PG[q]) for q in others]
        for j in range(1, max(PG[p]) + 1):
            for combo in itertools.product(*Kchoices):
                Kfac = [q ** e for q, part in zip(others, combo) for e in part]
                expK = math.lcm(*[q ** max(part) for q, part in zip(others, combo) if part]) if any(combo) else 1
                if not self_conj(p, expK): continue
                Hord = p ** j * math.prod(Kfac)
                if v % Hord: continue
                c = v // Hord; quots += 1
                Q0 = k + lam * (c - 1); Q1 = k + lam * (p * c - 1); dmax = p * Q0 - Q1; ncos = Hord // p
                for wt in W[p]:
                    for sg in (s, -s):
                        tries += 1
                        total = wt[0] * ncos + wt[1] * sg + wt[2] * Q1 + wt[3] * Q0 + (wt[4] - wt[5]) * k
                        if total >= 0: continue
                        mr = min_row(wt, p, p ** b, c, dmax)
                        if mr is not None and mr >= 0:
                            kills += 1; print("KILL", I["id"], I["key"], "p", p, "j", j, "K", Kfac, "wt", wt, "s", sg)
                        else: refused_types += 1
print("exists-row quotients", quots, "tries", tries, "total<0 but type check fails", refused_types, "kills", kills)
