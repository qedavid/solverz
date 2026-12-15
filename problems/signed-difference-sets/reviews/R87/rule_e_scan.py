"""Independent recomputation of Rule E over instances.csv (not using the ideator's code).
Scope: 4 | n, U ->> Z4 x Z8, 2 self-conjugate mod exp V. Rigid: n/4 = m^2, m odd, gcd(m, v) = 1, every prime of m
self-conjugate mod exp V. Kill on H = Z2^2 x V: no (b, eps) with 4|V| b + eps m = s/2, |b|, |b + eps m| <= c/2,
c = |U|/4. Also: kill by the congruence alone (no box)."""
import csv, re, math, sys, collections
WT = sys.argv[1]
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d, ]+)\]\)")
def selfconj(p, w):
    w0 = w
    while w0 % p == 0: w0 //= p
    if w0 <= 2: return True
    x = p % w0
    for _ in range(w0 + 1):
        if x == w0 - 1: return True
        x = x * p % w0
    return False
def pfac(x):
    f = {}; d = 2
    while d * d <= x:
        while x % d == 0: f[d] = f.get(d, 0) + 1; x //= d
        d += 1
    if x > 1: f[x] = f.get(x, 0) + 1
    return f
tally = collections.Counter(); kills = []
for r in csv.DictReader(open(WT + "/instances.csv", newline="", encoding="utf-8")):
    mt = KEY.match(r["key"]); v, k, lam = int(mt[1]), int(mt[2]), int(mt[3])
    grp = [int(x) for x in mt[4].split(",")]
    n = k - lam
    assert math.prod(grp) == v
    if n % 4: continue
    twos = sorted([g & -g for g in grp])
    if len(twos) < 2 or twos[-1] < 8 or twos[-2] < 4: continue
    w = 1
    for g in grp: w = math.lcm(w, g // (g & -g))
    nU = math.prod(twos); nV = v // nU
    if not selfconj(2, w): continue
    t = n + lam * v
    st = r["status"]
    tally[("scope", st)] += 1
    if t < 0: tally[("negative s^2", st)] += 1; continue
    s = math.isqrt(t)
    if s * s != t: tally[("s not integer", st)] += 1; continue
    assert s % 2 == 0
    m = math.isqrt(n // 4)
    if m * m * 4 != n or m % 2 == 0: tally[("not rigid-shape", st)] += 1; continue
    rigid = math.gcd(m, v) == 1 and all(selfconj(p, w) for p in pfac(m))
    if not rigid: tally[("not rigid", st)] += 1; continue
    c = nU // 4; H = 4 * nV
    sols = [(b, e) for e in (1, -1) for b in range(-c, c + 1) if H * b + e * m == s // 2 and 2 * abs(b) <= c and 2 * abs(b + e * m) <= c]
    cong = [(b, e) for e in (1, -1) for b in range(-s, s + 1) if H * b + e * m == s // 2]
    if sols: tally[("alive", st)] += 1; continue
    tally[("KILL", st)] += 1
    kills.append((r["id"], r["key"], st, "s/2=%d m=%d |H|=%d c/2=%d %s" % (s // 2, m, H, c // 2, "congruence" if not cong else "box (cong. sols %s)" % cong)))
for x in sorted(tally.items(), key=str): print(x)
for x in kills:
    if x[2] != "none": print(x)
print("killed none rows:", sum(1 for x in kills if x[2] == "none"), "of which by box only:", sum(1 for x in kills if x[2] == "none" and "box" in x[3]))
