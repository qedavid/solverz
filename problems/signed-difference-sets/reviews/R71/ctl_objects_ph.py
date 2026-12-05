"""Check 3a, the regime that matters: known sets and self-conjugate e with gcd(h, m) > 1 (some prime of m divides
|G/eG|, outside C5) where the congruence h W = sum D mod m is non-vacuous (m / gcd(h, m) > 1 or gcd(h, m) not | 0).
Counts pairs and failures; lists a few examples."""
import os, math, collections
import numpy as np
from ctl_objects_lib import load, is_sds, contract, DIRS
from rlib import selfconj, primes, lcm_all, divisors
st = collections.Counter(); seen = set(); ex = []
for d in DIRS:
    for f in sorted(os.listdir(d)):
        if not f.endswith('.txt'): continue
        dims, v, k, lam, D = load(os.path.join(d, f))
        key = (dims, D.tobytes())
        if key in seen: continue
        seen.add(key)
        n = k - lam; m = math.isqrt(n) if n > 0 else 0
        if m < 2 or m * m != n or not is_sds(D, k, lam): continue
        ps = primes(m); sig = int(D.sum())
        for e in divisors(lcm_all(dims)):
            if e < 2 or not all(selfconj(p, e) for p in ps): continue
            W, h = contract(D, dims, e)
            g = math.gcd(h, m)
            if h < 2 or g == 1: continue
            st['pairs with gcd(h,m) > 1'] += 1
            nonvac = m // g > 1
            if nonvac: st['  of which m/gcd(h,m) > 1'] += 1
            ok = all((h * int(w) - sig) % m == 0 for w in W.ravel())
            if not ok: st['FAIL'] += 1; ex.append(('FAIL', f, dims, k, lam, e))
            elif nonvac and len(ex) < 8: ex.append(('ok', f, dims, (v, k, lam), 'e', e, 'h', h, 'm', m, 'W values', sorted(set(int(x) for x in W.ravel()))))
print(dict(st)); [print(x) for x in ex]
