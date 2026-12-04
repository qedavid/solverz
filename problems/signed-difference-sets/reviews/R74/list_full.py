"""Validate the orbit-constant lists against a full enumeration (no multiplier assumption) on Z_q:
every integer vector with sum t, sum of squares sq and autocorrelation sq at 0, off elsewhere must be a translate
of an orbit-constant one (and conversely)."""
import math, sys
import numpy as np
from join_check import orbits, enum_list, translates, autocorr

def full(q, t, sq, off, bound):
    out = []
    z = [0] * q
    def rec(j, rs, rq):
        if j == q:
            if rs == 0 and rq == 0:
                vec = np.array(z, dtype=np.int64); ac = autocorr(vec, [q])
                if ac[0] == sq and (ac[1:] == off).all(): out.append(tuple(z))
            return
        left = q - j
        if rq < 0 or rs * rs > rq * left: return
        zm = min(bound, math.isqrt(rq))
        for val in range(-zm, zm + 1):
            z[j] = val; rec(j + 1, rs - val, rq - val * val)
        z[j] = 0
    rec(0, t, sq)
    return set(out)

for (name, q, p, t, sq, off, bound) in [("Z11 m=3 Y_tau", 11, 3, 3, 9, 0, 4), ("Z5 m=3 Y_tau", 5, 3, 3, 9, 0, 8),
                                       ("Z11 N1522 Y0", 11, 3, 19, 9 + 32, 32, 4), ("Z5 O130 Y0", 5, 3, 17, 9 + 56, 56, 8),
                                       ("Z11 N1528 Y0", 11, 3, 0, 0, 0, 4)]:
    if name == "Z11 N1528 Y0":
        s = math.isqrt(64 + 28 * 87); t, sq, off = s // 2, 9 + 28 * 8 // 4, 28 * 8 // 4
    els, orbs = orbits([q], p)
    L = enum_list([q], orbs, q, t, sq, off, bound)
    T = set()
    for y in L: T |= {x for x in translates(y, [q], els) if sum(x) == t}
    F = full(q, t, sq, off, bound)
    print(name, "orbit list", len(L), "translates", len(T), "full enumeration", len(F), "equal:", T == F, flush=True)
