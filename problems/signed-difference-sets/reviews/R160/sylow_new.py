"""For each Sylow-unique case: does the classical part (p odd, e even -> p^min(t,e/2) | s; p = 2 -> 2^min(t,w) | s)
already exclude it, or is the new part (odd e: ceil(e/2); p = 2: exact power 2^w || s when w < t) needed?"""
import csv, re, math
ids = open("scratch/audit/R160/sylow_unique.txt").read().split()
key = {r["id"]: r for r in csv.DictReader(open("papers/P2/data/cases.tsv", encoding="utf-8"), delimiter="\t")}
def fac(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def isqrt_exact(x):
    r = math.isqrt(x); return r if r * r == x else None
need_new, classical, odd = 0, 0, []
for i in ids:
    r = key[i]; m = re.match(r"SDS\((-?\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)", r["key"])
    v, k, lam = map(int, m.group(1, 2, 3)); n = k - lam; s = isqrt_exact(k + lam * (v - 1))
    def ok(strict):  # True if some sign-free s survives every prime's condition
        for p, t in fac(v).items():
            if n % p: continue
            e = fac(abs(n)).get(p, 0)
            if p == 2:
                if isqrt_exact(n) is None: return False
                w = fac(isqrt_exact(n)).get(2, 0)
                if s % 2 ** min(t, w): return False
                if strict and w < t and s % 2 ** (w + 1) == 0: return False
            else:
                b = math.ceil(e / 2) if strict else e // 2
                if s % p ** min(t, b): return False
        return True
    if s is None: continue
    if ok(False) and not ok(True): need_new += 1; odd.append((i, v, k, lam))
    elif not ok(False): classical += 1
print("Sylow-unique", len(ids), "need the new part", need_new, "classical part suffices", classical)
print(odd[:8])
cl = []
for i in ids:
    if i in [o[0] for o in odd]: continue
    r = key[i]; cl.append((i, r["key"], r["status"], r["census"]))
print(cl)
st = __import__("collections").Counter((key[i]["status"], key[i]["census"]) for i in ids); print(st)
