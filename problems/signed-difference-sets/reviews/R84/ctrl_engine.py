"""Engine control: case I / case II tasks (as mktasks.py encodes them) for every exists row with a pair;
D + the engine must never return NONE for case I together with NONE/IMPOSSIBLE for case II."""
import math, sys
from common_ref import rows, primes, tan_units, mult_res
t1, t2, meta = [], [], []
for i, x in rows().items():
    if x["status"] != "exists": continue
    v, k, lam = x["v"], x["k"], x["lam"]; n = k - lam
    if n <= 0: continue
    s = math.isqrt(k + lam * (v - 1))
    for p in primes(math.gcd(v, n)):
        for r in primes(v):
            if r == p or n % r == 0: continue
            Ts = tan_units(p, r, n)
            gen = [T for T in Ts if len({pow(T, e, p * r) % r for e in range(r)}) == len({U % r for U in Ts})]
            if len({U % r for U in Ts}) < 2: continue
            e = 0; nn = n
            while nn % p == 0: nn //= p; e += 1
            t1.append(f"{i} {p},{r} {gen[0]}")
            M = mult_res(r, n); gm = [g for g in M if len({pow(g, a, r) for a in range(r)}) == len(M)][0]
            if e >= 2:
                t2.append(f"{i} {r} {gm} {p} {(s * pow(r, -1, p) + v // r) % p}")
            meta.append((i, p, r, e))
open("ctrl_t1.txt", "w").write("\n".join(t1) + "\n"); open("ctrl_t2.txt", "w").write("\n".join(t2) + "\n")
import json; json.dump(meta, open("ctrl_meta.json", "w"))
print(len(t1), len(t2), len({m[0] for m in meta}))
