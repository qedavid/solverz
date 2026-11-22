# Independent recheck of A2 (rule S8') over instances.csv: scope from the invariant factors, feasibility by a
# numpy reachability DP over the 16 coset types of A1 (not by the ideator's count argument).
import csv, re, math, sys, json
import numpy as np
TYPES = []
TAB = {0: (0, 2, 3, 4), 1: (1, 2, 3, 4), 2: (1,), 3: (0,)}
for d, Ns in TAB.items():
    for N in Ns:
        for sg in ((1,) if d == 0 else (1, -1)): TYPES.append((sg * d, N))
def nu(p, x):
    c = 0
    while x % p == 0: x //= p; c += 1
    return c
def selfconj(p, m):
    # exists j with p^j = -1 mod m (m >= 1); m in {1,2}: true
    if m <= 2: return True
    if math.gcd(p, m) != 1: return False
    y = p % m
    for _ in range(m + 1):
        if y == m - 1: return True
        y = y * p % m
    return False
def feasible(Wn, sum_d, Q, B):
    # cosets: Wn of them, each a type (d, N) or the empty coset (0,0); need sum d = sum_d, sum d^2 = Q, sum N = B
    if Q < 0 or B < 0 or abs(sum_d) > Q: return False
    R = np.zeros((Q + 1, B + 1, 2 * Q + 1), dtype=bool); R[0, 0, Q] = True
    for _ in range(Wn):
        new = R.copy()
        for (d, N) in TYPES:
            if d == 0 and N == 0: continue
            dq = d * d
            if dq > Q or N > B: continue
            if d >= 0: new[dq:, N:, d:] |= R[:Q + 1 - dq, :B + 1 - N, :2 * Q + 1 - d]
            else: new[dq:, N:, :2 * Q + 1 + d] |= R[:Q + 1 - dq, :B + 1 - N, -d:]
        if (new == R).all(): break
        R = new
    return bool(R[Q, B, Q + sum_d])
rows = []
for r in csv.DictReader(open("../../../instances.csv", encoding="utf-8")):
    m = re.match(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]*)\]\)", r["key"])
    v, k, lam = int(m[1]), int(m[2]), int(m[3]); grp = [int(x) for x in m[4].split(",")]
    n = k - lam
    if [nu(3, g) for g in grp].count(1) != 2 or any(nu(3, g) >= 2 for g in grp): continue
    if n % 9: continue
    W = v // 9; expW = math.lcm(*[g // 3 ** nu(3, g) for g in grp])
    sc = selfconj(3, expW)
    t = n + lam * v
    s = math.isqrt(t) if t >= 0 else -1
    rows.append(dict(id=r["id"], key=r["key"], status=r["status"], v=v, k=k, lam=lam, n=n, W=W, expW=expW, sc=sc,
                     sq=(s * s == t), s=s, nu3n=nu(3, n)))
print("rows with Sylow-3 = Z3xZ3 and 9 | n:", len(rows))
which = sys.argv[1] if len(sys.argv) > 1 else "all"
out = []
for x in rows:
    if not x["sc"] or not x["sq"] or x["W"] < 2: continue
    if which == "nu2" and x["nu3n"] != 2: continue
    n1 = x["n"] // 9
    ok = (x["s"] % 3 == 0) and feasible(x["W"], x["s"] // 3, n1 + x["lam"], 4 * n1)
    x["feasible"] = ok; out.append(x)
    if not ok: print("DEAD", x["id"], x["key"], x["status"], "nu3(n)=", x["nu3n"]); sys.stdout.flush()
json.dump(out, open("dp_rows_%s.json" % which, "w"))
import collections
print(collections.Counter((x["status"], x["nu3n"], x["feasible"]) for x in out))
