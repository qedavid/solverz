"""Check 3c: broken inputs. (a) Known sets with one sign flipped, or two nonzeros swapped with zeros (not SDSs): the
congruence h W = sum D mod m on self-conjugate e (non-vacuous: m / gcd(h, m) > 1) or the moments must fail.
(b) Swap test on genuine sets: the congruence must hold (already ctl_objects); here only broken ones."""
import os, random, math, collections
import numpy as np
from ctl_objects_lib import load, is_sds, contract, DIRS
from rlib import selfconj, primes, lcm_all, divisors
random.seed(7); st = collections.Counter(); seen = set()
for d in DIRS:
    for f in sorted(os.listdir(d)):
        if not f.endswith('.txt'): continue
        dims, v, k, lam, D = load(os.path.join(d, f))
        if D.tobytes() + bytes(str(dims), 'ascii') in seen: continue
        seen.add(D.tobytes() + bytes(str(dims), 'ascii'))
        n = k - lam; m = math.isqrt(n) if n > 0 else 0
        if m < 2 or m * m != n: continue
        ps = primes(m)
        E = [e for e in divisors(lcm_all(dims)) if e >= 2 and all(selfconj(p, e) for p in ps)]
        E = [e for e in E if (lambda h: h >= 2 and m // math.gcd(h, m) > 1)(int(np.prod([math.gcd(a, e) for a in dims])))]
        if not E: continue
        for trial in range(3):
            B = D.copy(); nz = np.argwhere(B != 0); z = np.argwhere(B == 0)
            if trial == 0:
                i = tuple(nz[random.randrange(len(nz))]); B[i] = -B[i]; kind = 'flip'
            else:
                if len(z) == 0: continue
                i = tuple(nz[random.randrange(len(nz))]); j = tuple(z[random.randrange(len(z))]); B[j] = B[i]; B[i] = 0; kind = 'move'
            if is_sds(B, k, lam): st[kind + ' still an SDS (skip)'] += 1; continue
            sig = int(B.sum()); caught = False
            for e in E:
                W, h = contract(B, dims, e); c = v // h
                cong = all((h * int(w) - sig) % m == 0 for w in W.ravel())
                mom = int((W * W).sum()) == n + lam * c and abs(sig) ** 2 == k + lam * (v - 1)
                if not (cong and mom): caught = True; break
            st[(kind, 'refused' if caught else 'PASSED (not refused)')] += 1
print(dict(st))
