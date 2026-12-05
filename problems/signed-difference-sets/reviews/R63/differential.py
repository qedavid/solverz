# H99 refuter: differential test of indep/tower.exe against a naive brute force from the definitions on tiny quotients.
# Brute force: every Y on H = C_{p^j} x K with |Y| <= c, sum = +-s, sum Y^2 = k + lam(c-1), autocorrelation lam*c,
# Ma congruence on every level (coset sums computed from Y), marking at level 0. The engine must agree (FOUND/KILL).
import itertools, math, random, subprocess, sys
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
SHAPES = [(3, 1, [2], 3), (3, 1, [1], 3), (2, 2, [3], 1), (2, 3, [1], 2), (5, 1, [2], 1), (2, 2, [1], 3), (3, 1, [4], 1), (7, 1, [1], 2), (2, 1, [3], 2), (3, 2, [1], 1)]
def vp(x, p):
    c = 0
    while x % p == 0: x //= p; c += 1
    return c
def brute(p, j, K, c, k, lam, s):
    ko = math.prod(K); pj = p ** j; N = pj * ko; b = vp(k - lam, p) // 2; pb = p ** b
    def add(a, g): return ((a // ko + g // ko) % pj) * ko + ((a % ko) + (g % ko)) % ko  # K cyclic here
    Q = k + lam * (c - 1)
    y = [0] * N
    def ok():
        if sum(y) not in (s, -s): return False
        for g in range(1, N):
            if sum(y[h] * y[add(h, g)] for h in range(N)) != lam * c: return False
        A = sum(abs(t) for t in y)
        if A > k or (k - A) % 2 or sum(c if (c - t) % 2 == 0 else c - 1 for t in y) < k: return False
        Y = y[:]
        for t in range(j):
            m = p ** (j - t - 1); up = [0] * (m * ko)
            for xq in range(m):
                for kq in range(ko):
                    vals = [Y[(xq + i * m) * ko + kq] for i in range(p)]
                    if any((a - vals[0]) % pb for a in vals): return False
                    up[xq * ko + kq] = sum(vals)
            Y = up
        return True
    def go(i, sq):
        if sq > Q: return False
        if i == N: return sq == Q and ok()
        for t in range(-c, c + 1):
            y[i] = t
            if go(i + 1, sq + t * t): return True
        y[i] = 0
        return False
    return go(0, 0)
agree = dis = 0; outc = {}
for trial in range(int(sys.argv[2]) if len(sys.argv) > 2 else 200):
    p, j, K, cmax = random.choice(SHAPES)
    c = random.randint(1, cmax); ko = math.prod(K); v = p ** j * ko * c
    cands = []
    for k in range(1, v + 1):
        for lam in range(-k, k):
            n = k - lam
            if n < p * p or vp(n, p) < 2: continue
            tot = k + lam * (v - 1)
            if tot < 0 or math.isqrt(tot) ** 2 != tot: continue
            if k + lam * (c - 1) < 0: continue
            cands.append((k, lam))
    if not cands: continue
    k, lam = random.choice(cands); s = math.isqrt(k + lam * (v - 1))
    bf = brute(p, j, K, c, k, lam, s)
    o = subprocess.run(["./indep/tower.exe", str(v), str(k), str(lam), str(p), str(j), ",".join(map(str, K)), "100000000", "both"],
                       capture_output=True, text=True).stdout.split()
    eng = o[0] if o else "ERR"
    good = (bf and eng == "FOUND") or (not bf and eng == "KILL")
    outc[(bf, eng)] = outc.get((bf, eng), 0) + 1
    if good: agree += 1
    else: dis += 1; print("DISAGREE", p, j, K, c, v, k, lam, "brute", bf, "engine", eng, flush=True)
print("agree", agree, "disagree", dis, outc)
