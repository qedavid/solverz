"""Independent recount of C110's 441: exists rows (instances.csv at p2-baseline-3) on which the hypothetical
'whole Sylow' Ma rule p^b > 2 v / (|S| |K'|) fires; and the true (cyclic) rule p^b > 2 v / (exp S |K'|)."""
import csv, io, math, re, subprocess, sys
from collections import Counter
txt = subprocess.run(["git", "show", "signed-difference-sets/p2-baseline-3:./instances.csv"], capture_output=True,
                     text=True, encoding="utf-8", check=True, cwd=sys.argv[1]).stdout
rows = list(csv.DictReader(io.StringIO(txt)))
def vp(n, p):
    e = 0
    while n % p == 0: n //= p; e += 1
    return e
def primes(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    return out + ([n] if n > 1 else [])
def selfconj(p, d):  # -1 in <p> mod d (d coprime to p); d <= 2 trivially
    if d <= 2: return True
    return any(pow(p, i, d) == d - 1 for i in range(1, d + 1))
fire_full, fire_cyc, both = [], [], []
for r in rows:
    m = re.fullmatch(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", r["key"]); assert m, r["key"]
    v, k, lam = map(int, m.group(1, 2, 3)); f = list(map(int, m.group(4).split(",")))
    assert math.prod(f) == v
    n = k - lam
    best_full = best_cyc = 0
    for p in primes(n) if n > 0 else []:
        b = vp(n, p) // 2
        if b < 1 or v % p: continue
        Sp = [p ** vp(d, p) for d in f if d % p == 0]
        S, ex = math.prod(Sp), max(Sp)
        Kf = [d // p ** vp(d, p) for d in f]
        eK = math.lcm(*Kf)
        Kp = max(math.prod(math.gcd(x, d) for x in Kf) for d in range(1, eK + 1) if eK % d == 0 and selfconj(p, d))
        best_full = max(best_full, p ** b * S * Kp / (2 * v))
        best_cyc = max(best_cyc, p ** b * ex * Kp / (2 * v))
    if r["status"] == "exists":
        if best_full > 1: fire_full.append(r["id"])
        if best_cyc > 1: fire_cyc.append(r["id"])
print("exists rows:", sum(r["status"] == "exists" for r in rows))
print("whole-Sylow rule fires on exists rows:", len(fire_full))
print("cyclic rule fires on exists rows:", len(fire_cyc), fire_cyc[:10])
print("first few:", fire_full[:12])
ids = {r["id"]: r for r in rows}
print("N2 (9,8,-1) in list?", "N2" in fire_full, [ids[i]["key"] for i in fire_full[:5]])
