import sys, csv, time, math
sys.path.insert(0, r"F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/refuter/r4q")
from q2 import *
out = open("q2-exists.tsv", "w"); t00 = time.time()
for r in rows():
    if r["status"] != "exists": continue
    v, k, lam, ds = parse(r["key"]); n = k - lam
    if n == 0 or math.gcd(v, abs(n)) != 1: continue
    s2 = k + lam * (v - 1); s = math.isqrt(s2)
    if s * s != s2: continue
    t0 = time.time(); res = []
    for q in primes_of(v):
        for rr in primes_of(v):
            if time.time() - t0 > 120: res.append("timeout"); break
            try:
                kill, info = q2_row(v, k, lam, ds, q, rr)
            except Exception as ex:
                res.append(("err", q, rr, str(ex)[:40])); continue
            ncap = sum(1 for x in info if x[2] == "cap")
            res.append((q, rr, int(kill), len(info), ncap))
    killed = any(isinstance(x, tuple) and len(x) == 5 and x[2] == 1 for x in res)
    out.write(f"{r['id']}\t{r['key']}\t{int(killed)}\t{time.time()-t0:.1f}\t{res}\n"); out.flush()
print("done", time.time() - t00)
