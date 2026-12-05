"""Exhaustive C9-orbit search (fixed translate: D constant on M-orbits, sign sum +s) on groups of order 49, the setting of
the W2 rows (M = <2> mod 7 on C7^r). W2 predicts none when k is off (v +- 1)/2; found sets must satisfy S + S^-1 = 1 + G."""
import ctypes, itertools, math, sys, time
import numpy as np
from h97_rules import w2_hyp, factor, exp_of
from h97_brute import tables

if sys.platform == "win32":
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x4000)


def mgroup(shape, n):
    e = exp_of(shape)
    units = [t for t in range(1, e + 1) if math.gcd(t, e) == 1]
    def gen(q):
        out, x = set(), 1 % e
        for _ in range(e + 1):
            out.add(x); x = x * q % e
        return out
    M = set(t % e for t in units)
    for q in factor(n):
        M &= gen(q)
    return sorted(M)


def orbit_search(shape, k, lam, chunk=100000):
    v, co, addt, negt, mult = tables(shape)
    n = k - lam
    s = math.isqrt(n + lam * v)
    M = mgroup(shape, n)
    seen, orbs = set(), []
    for x in range(v):
        if x in seen:
            continue
        o = sorted({int(mult(t)[x]) for t in M})
        seen |= set(o)
        orbs.append(o)
    sizes = [len(o) for o in orbs]
    cands = []
    found = []

    def flush():
        A = np.zeros((len(cands), v), dtype=np.int32)
        for i, c in enumerate(cands):
            for oi, sg in c:
                A[i, orbs[oi]] = sg
        keep = np.arange(len(A))
        for g in range(1, v):
            ac = np.einsum("ij,ij->i", A[keep], A[keep][:, addt[:, g]])
            keep = keep[ac == lam]
            if not len(keep):
                break
        found.extend(A[i].copy() for i in keep)
        cands.clear()

    suffix = [sum(sizes[i:]) for i in range(len(sizes) + 1)]
    total = [0]

    def rec(i, kk, ss, cur):
        if kk == k and ss == s and i <= len(orbs):
            if i == len(orbs) or True:
                # remaining orbits all zero
                cands.append(list(cur)); total[0] += 1
                if len(cands) >= chunk:
                    flush()
            return
        if i == len(orbs) or kk + suffix[i] < k:
            return
        z = sizes[i]
        # option 0 (skip), then +1, -1
        rec(i + 1, kk, ss, cur)
        if kk + z <= k:
            for sg in (1, -1):
                if abs(s - (ss + sg * z)) <= k - kk - z:
                    cur.append((i, sg)); rec(i + 1, kk + z, ss + sg * z, cur); cur.pop()

    rec(0, 0, 0, [])
    if cands:
        flush()
    return found, total[0], M, sizes, (v, co, addt, negt, mult, s)


def ident(D, tb):
    v, co, addt, negt, mult, s = tb
    two = mult(2)
    fixed = np.array_equal(D[two], D)
    S = (D != 0).astype(np.int64)
    t = np.ones(v, dtype=np.int64); t[0] = 0
    return fixed, np.array_equal((S + S[negt]) % 2, t)


CASES = [((7, 7), 36, 6), ((7, 7), 36, 18), ((7, 7), 48, 2), ((7, 7), 48, 26), ((7, 7), 49, 19), ((7, 7), 49, -1),
         ((49,), 36, 6), ((49,), 36, 18), ((49,), 48, 2), ((49,), 48, 26), ((49,), 49, 19),
         ((7, 7), 25, 3), ((7, 7), 25, 7), ((49,), 25, 3), ((49,), 25, 7)]
for shape, k, lam in CASES:
    t0 = time.time()
    v = math.prod(shape)
    hyp, why = w2_hyp(v, k - lam, shape)
    found, tot, M, sizes, tb = orbit_search(shape, k, lam)
    res = [ident(D, tb) for D in found]
    print(shape, (v, k, lam), "W2hyp", hyp, "predicted", "none" if k not in ((v-1)//2, (v+1)//2) else "allowed",
          "|M|", len(M), "orbits", len(sizes), "candidates", tot, "found", len(found),
          "fixed", sum(r[0] for r in res), "identity", sum(r[1] for r in res), f"[{time.time()-t0:.1f}s]", flush=True)
