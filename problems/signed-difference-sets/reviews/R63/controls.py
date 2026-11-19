# H99 refuter: controls on known sets (own code). For every known set D and every Ma quotient H = C_{p^j} x K
# (p^2 | n, p | v, K from the p'-parts with p^i = -1 mod exp K), compute Y_t on every level and check every
# necessary condition the tower/count rules use; optionally run indep/tower.exe on the row (must not KILL).
import os, sys, math, itertools, subprocess
OBJ = sys.argv[1]
RUN = len(sys.argv) > 2 and sys.argv[2] == "run"
CAP = sys.argv[3] if len(sys.argv) > 3 else "20000000"
def vp(x, p):
    c = 0
    while x % p == 0: x //= p; c += 1
    return c
def primes(n):
    out, d = [], 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0: n //= d
        d += 1
    if n > 1: out.append(n)
    return out
def selfconj(p, m):
    if m == 1: return True
    return any(pow(p, i, m) == m - 1 for i in range(1, m + 1))
def read(path):
    L = open(path).read().split("\n")
    g, par = L[0].split(" ", 1)
    shape = [int(x[1:]) for x in g.split("x")]
    v, k, lam = map(int, par.strip("()").split(","))
    D = {}
    for l in L[1:]:
        t = l.split()
        if not t: continue
        D[tuple(int(x) for x in t[:-1])] = 1 if t[-1] == "+" else -1
    return shape, v, k, lam, D
def quotients(shape, p, allk=False):
    odd = [m // p ** vp(m, p) for m in shape]
    divs = [[d for d in range(1, o + 1) if o % d == 0] for o in odd]
    valid = [d for d in itertools.product(*divs) if selfconj(p, math.lcm(*d))]
    if not allk:
        valid = [d for d in valid if not any(e != d and all(x % y == 0 for x, y in zip(e, d)) for e in valid)]
    out = []
    for si, m in enumerate(shape):
        for j in range(1, vp(m, p) + 1):
            out += [(si, j, d) for d in valid]
    return out
def maxmark(y, c): return c if (c - y) % 2 == 0 else c - 1
def check(shape, v, k, lam, D, p, si, j, d):
    n = k - lam; b = vp(n, p) // 2; pb = p ** b; nprime = n // pb ** 2
    ks = [x for x in d if x > 1]; ko = math.prod(ks)
    pj = p ** j; c = v // (pj * ko)
    def kidx(co):
        r = 0
        for i, di in enumerate(d):
            if di > 1: r = r * di + co[i] % di
        return r
    Y = [0] * (pj * ko)
    for co, s in D.items(): Y[(co[si] % pj) * ko + kidx(co)] += s
    s = sum(D.values()); bad = []
    kshape = ks
    def kadd(a, g):
        ra, rg, r = [], [], 0
        for m in reversed(kshape): ra.append(a % m); a //= m; rg.append(g % m); g //= m
        for i, m in enumerate(kshape): r = r * m + (ra[len(kshape) - 1 - i] + rg[len(kshape) - 1 - i]) % m
        return r
    for t in range(j + 1):
        pm = p ** (j - t); ct = p ** t * c; N = pm * ko
        add = lambda a, g: ((a // ko + g // ko) % pm) * ko + kadd(a % ko, g % ko)
        if sum(Y) != s: bad.append(f"t{t} sum")
        if sum(y * y for y in Y) != k + lam * (ct - 1): bad.append(f"t{t} sq")
        for g in range(1, N):
            if sum(Y[h] * Y[add(h, g)] for h in range(N)) != lam * ct: bad.append(f"t{t} ac g{g}"); break
        if any(abs(y) > ct for y in Y): bad.append(f"t{t} box")
        if any(y % p ** min(t, b) for y in Y): bad.append(f"t{t} div")
        A = sum(abs(y) for y in Y)
        if A > k or (k - A) % 2 or sum(maxmark(y, ct) for y in Y) < k: bad.append(f"t{t} mark")
        if t == j: break
        m = pm // p; up = [0] * (m * ko); F2 = 0; noncon = []
        for xq in range(m):
            for kq in range(ko):
                vals = [Y[(xq + i * m) * ko + kq] for i in range(p)]
                up[xq * ko + kq] = sum(vals)
                if any((a - vals[0]) % pb for a in vals): bad.append(f"t{t} F1")
                F2 += sum((vals[a] - vals[b2]) ** 2 for a in range(p) for b2 in range(a + 1, p))
                if len(set(vals)) > 1: noncon.append(vals)
        if F2 != (p - 1) * n: bad.append(f"t{t} F2")
        if nprime == 1:
            ok = len(noncon) == 1 and all(sorted(x).count(sorted(x)[0]) in (1, p - 1) and max(x) - min(x) == pb and len(set(x)) == 2 for x in noncon)
            if p == 2: ok = len(noncon) == 1 and max(noncon[0]) - min(noncon[0]) == pb
            if not ok: bad.append(f"t{t} n1 {noncon}")
        Y = up
    return bad, c, b, nprime
tot = viol = runs = 0; res = {}
for f in sorted(os.listdir(OBJ)):
    if not (f.startswith("O") and f.endswith(".txt")): continue
    shape, v, k, lam, D = read(os.path.join(OBJ, f))
    n = k - lam
    if n <= 1: continue
    for p in primes(n):
        if vp(n, p) < 2 or v % p: continue
        for (si, j, d) in quotients(shape, p, allk=True):
            bad, c, b, nprime = check(shape, v, k, lam, D, p, si, j, d)
            tot += 1
            if bad: viol += 1; print("VIOL", f, shape, (v, k, lam), p, si, j, d, bad[:5], flush=True)
    if RUN:
        for p in primes(n):
            if vp(n, p) < 2 or v % p: continue
            for (si, j, d) in quotients(shape, p):
                if j != vp(shape[si], p): continue
                key = (v, k, lam, p, j, tuple(sorted(x for x in d if x > 1)))
                if key in res: continue
                kk = ",".join(str(x) for x in d)
                try:
                    o = subprocess.run(["./indep/tower.exe", str(v), str(k), str(lam), str(p), str(j), kk, CAP, "both"],
                                       capture_output=True, text=True, timeout=300).stdout.strip()
                except subprocess.TimeoutExpired: o = "TIMEOUT"
                res[key] = o.split()[0] if o else "ERR"; runs += 1
                print("RUN", f, shape, (v, k, lam), p, j, d, o[:60], flush=True)
print(f"facts: {tot} (object, quotient) pairs, {viol} with violations; tower runs {runs}:",
      {r: list(res.values()).count(r) for r in set(res.values())})
