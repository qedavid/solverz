# H99 refuter: every `exists` row of WT instances.csv x every maximal Ma quotient (max j): indep/tower.exe (cap, both
# signs) and counts_exact.py at every level must not kill.  Usage: python controls_exists.py <instances.csv> <cap>
import csv, sys, math, subprocess, itertools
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
    return m == 1 or any(pow(p, i, m) == m - 1 for i in range(1, m + 1))
def quotients(shape, p):
    odd = [m // p ** vp(m, p) for m in shape]
    divs = [[d for d in range(1, o + 1) if o % d == 0] for o in odd]
    valid = [d for d in itertools.product(*divs) if selfconj(p, math.lcm(*d))]
    valid = [d for d in valid if not any(e != d and all(x % y == 0 for x, y in zip(e, d)) for e in valid)]
    return [(si, vp(m, p), d) for si, m in enumerate(shape) if m % p == 0 for d in valid]
cap = sys.argv[2]
tally = {}
for r in csv.DictReader(open(sys.argv[1], encoding="utf-8")):
    if r["status"] != "exists": continue
    inner = r["key"][4:-1]; nums, sh = inner.split(",[")
    v, k, lam = map(int, nums.split(",")); shape = [int(x) for x in sh.rstrip("]").split(",")]
    n = k - lam
    if n <= 1: continue
    seen = set()
    for p in primes(n):
        if vp(n, p) < 2 or v % p: continue
        for si, j, d in quotients(shape, p):
            ks = tuple(sorted(x for x in d if x > 1))
            if (p, j, ks) in seen: continue
            seen.add((p, j, ks))
            kk = ",".join(map(str, ks)) if ks else "1"
            try:
                o = subprocess.run(["./indep/tower.exe", str(v), str(k), str(lam), str(p), str(j), kk, cap, "both"],
                                   capture_output=True, text=True, timeout=600).stdout.strip()
            except subprocess.TimeoutExpired: o = "TIMEOUT"
            w = o.split()[0] if o else "ERR"
            tally[w] = tally.get(w, 0) + 1
            cs = []
            for t in range(j):
                try:
                    co = subprocess.run([sys.executable, "counts_exact.py", str(v), str(k), str(lam), str(p), str(j), kk, str(t)],
                                        capture_output=True, text=True, timeout=120).stdout.strip()
                except subprocess.TimeoutExpired: co = "TIMEOUT"
                cw = co.split()[0] if co else "ERR"
                tally["counts_" + cw] = tally.get("counts_" + cw, 0) + 1
                cs.append(cw)
            print(r["id"], r["key"], p, j, kk, "tower:", o[:40], "counts:", cs, flush=True)
print("TALLY", tally)
