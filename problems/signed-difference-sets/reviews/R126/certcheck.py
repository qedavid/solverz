"""Re-verify ../signed-lehmer/pell_certs.json with own code.
N-1 certs: Pocklington conditions per witness, F = product of FULL prime powers, then
  P: F^2 > n;  B: Brillhart-Lehmer-Selfridge 1975 Thm 5, m = 1 (F even, R odd, n < (F+1)(2F^2+(r-1)F+1),
     R = 2Fs + r, 1 <= r < 2F, and s = 0 or r^2 - 8s not a square).
"MR13" leaves: proved here WITHOUT the Sorenson-Webster bound where possible: trial division below 10^12,
else an own recursive Pocklington proof (n-1 factored by own Pollard rho); reports any leaf left to MR13 only."""
import json, math, random, sys
from pellenum import bpsw, issq
certs = {int(k): v for k, v in json.load(open("../signed-lehmer/pell_certs.json")).items()}
BOUND = 3317044064679887385961981
BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)

def mr(n, a):
    d, s = n - 1, 0
    while d % 2 == 0: d //= 2; s += 1
    x = pow(a, d, n)
    if x in (1, n - 1): return True
    for _ in range(s - 1):
        x = x * x % n
        if x == n - 1: return True
    return False

def rho(n, seed):
    if n % 2 == 0: return 2
    rng = random.Random(seed)
    while True:
        x = y = rng.randrange(2, n); c = rng.randrange(1, n); g = 1
        while g == 1:
            x = (x * x + c) % n; y = (y * y + c) % n; y = (y * y + c) % n
            g = math.gcd(abs(x - y), n)
        if g != n: return g

def factor(n):
    out = []
    for p in range(2, 10000):
        while n % p == 0: out.append(p); n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if bpsw(m): out.append(m); continue
        g = rho(m, m)
        stack += [g, m // g]
    return sorted(out)

proved = {}
def prove_small(n, depth=0):
    """own proof: trial division or Pocklington with a full factorization of n-1 (recursive)."""
    if n in proved: return proved[n]
    if n < 10**12:
        r = n > 1 and all(n % d for d in range(2, math.isqrt(n) + 1)); proved[n] = r; return r
    fs = factor(n - 1)
    for p in set(fs):
        if not prove_small(p, depth + 1): proved[n] = False; return False
        if not any(pow(a, n - 1, n) == 1 and math.gcd(pow(a, (n - 1) // p, n) - 1, n) == 1 for a in range(2, 300)):
            proved[n] = False; return False
    proved[n] = True       # F = n - 1 > sqrt n
    return True

def full(n, p):
    m, F = n - 1, 1
    while m % p == 0: m //= p; F *= p
    return F

def check(n, log):
    c = certs[n]
    if c["kind"] == "MR13":
        assert n < BOUND and all(mr(n, a) for a in BASES if a % n), n
        ok = prove_small(n)
        log.append((n, "leaf", ok)); return ok
    F, okw = 1, True
    for p, a in c["witness"].items():
        p = int(p)
        okw &= (n - 1) % p == 0 and pow(a, n - 1, n) == 1 and math.gcd(pow(a, (n - 1) // p, n) - 1, n) == 1
        okw &= check(p, log)
        F *= full(n, p)
    R = (n - 1) // F
    if c["kind"] == "N-1/P": crit = F * F > n
    else:
        s, r = divmod(R, 2 * F)
        crit = F % 2 == 0 and R % 2 == 1 and 1 <= r < 2 * F and n < (F + 1) * (2 * F * F + (r - 1) * F + 1) \
            and (s == 0 or not issq(r * r - 8 * s))
    log.append((n, c["kind"], okw and crit, len(str(F)), len(str(n))))
    return okw and crit

top = [int(l.split("\t")[-1].strip()[2:]) for l in open("../signed-lehmer/pell.out")]
for q in top:
    st = [l for l in open("../signed-lehmer/pell.out") if l.strip().endswith("q=%d" % q)][0].split("\t")[2]
    if q not in certs:
        print(len(str(q)), "digits: no certificate; label", st, "| BPSW", bpsw(q)); continue
    log = []
    ok = check(q, log)
    print(len(str(q)), "digits:", certs[q]["kind"], "VALID" if ok else "INVALID", "| label", st,
          "| F digits", [x[3] for x in log if x[0] == q and len(x) > 3], "| leaves", sum(1 for x in log if x[1] == "leaf"),
          "all leaves proved without SW" if all(x[2] for x in log if x[1] == "leaf") else "SOME LEAF NOT PROVED")
    sys.stdout.flush()
