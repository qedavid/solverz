"""Lemma S (global.md s.2) tested on every cyclic (v,k,lambda) difference set fixed by a numerical multiplier t,
found by exhausting unions of t-orbits on Z_v. For each j | F = ord_v(t) with r = F/j > 1 and all primes of
r > lambda: Fix = {x : t^j x = x}; check (a) D cap Fix is a (|Fix|, kappa, lambda) difference set in Fix,
(b) every other coset of Fix meets D in <= 1 point. Also counts cases where r has a prime <= lambda and (a) fails."""
import math, itertools
from ntlib import factor, order_mod

def orbits(v, t):
    seen, orbs = set(), []
    for x in range(v):
        if x in seen: continue
        o, y = [], x
        while y not in o: o.append(y); y = y * t % v
        seen.update(o); orbs.append(o)
    return orbs

def is_ds(D, v, lam):
    cnt = [0] * v
    for a in D:
        for b in D:
            if a != b: cnt[(a - b) % v] += 1
    return all(c == lam for c in cnt[1:])

def unions(orbs, k, i=0, cur=()):
    if k == 0: yield cur; return
    if i == len(orbs): return
    o = orbs[i]
    if len(o) <= k: yield from unions(orbs, k - len(o), i + 1, cur + tuple(o))
    yield from unions(orbs, k, i + 1, cur)

def check(v, k, lam, t):
    F = order_mod(t, v); found = ok = bad_hyp_fail = 0
    for D in unions(orbits(v, t), k):
        if not is_ds(D, v, lam): continue
        found += 1; Dset = set(D)
        for j in range(1, F):
            if F % j: continue
            r = F // j; tj = pow(t, j, v)
            fix = [x for x in range(v) if (tj * x - x) % v == 0]; d = v // len(fix)   # Fix = d Z_v
            DF = [x for x in D if x in set(fix)]
            a_ok = (len(fix) == 1) or is_ds([x // d for x in DF], len(fix), lam)
            b_ok = all(sum(1 for x in D if x % d == c) <= 1 for c in range(1, d))
            if min(factor(r)) > lam:
                ok += a_ok and b_ok
                if not (a_ok and b_ok): print("  LEMMA S FAILS", (v, k, lam), "t", t, "D", sorted(D), "j", j)
            elif not (a_ok and b_ok): bad_hyp_fail += 1
    print(f"({v},{k},{lam}) t={t} ord={F}: {found} sets fixed by t; Lemma S instances checked OK: {ok}; "
          f"instances with a prime of r <= lambda where (a) or (b) fails: {bad_hyp_fail}")

for (v, k, lam, t) in [(7,3,1,2), (13,4,1,3), (21,5,1,2), (31,6,1,5), (57,8,1,7), (73,9,1,2), (91,10,1,3),
                       (133,12,1,11), (183,14,1,13), (273,17,1,2), (11,5,2,3), (37,9,2,7), (31,10,3,7),
                       (15,7,3,2), (40,13,4,3), (63,31,15,2), (35,17,8,3), (121,40,13,3), (85,21,5,2)]:
    check(v, k, lam, t)
