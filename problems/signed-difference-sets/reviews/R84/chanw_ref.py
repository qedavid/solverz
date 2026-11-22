"""Composite w (N6452: Z_165 -> Z_3 x Z_55; N13189: Z_231 -> Z_3 x Z_77): channel lists recomputed exactly.
Tan group read as C77's hq with m = p w; form A (some t with t - 1 a unit mod w) => one translate fixed by all of T,
so lines are constant on the true orbits of T on Z_w (sizes vary). Same exact test as chan_ref.py."""
import sys, math, itertools
import numpy as np
from common_ref import rows, primes
from w_rows import alphabet, wt

def tan_w(p, w, n):
    m = p * w; out = set()
    for T in range(m):
        if math.gcd(T, m) != 1 or T % p != 1: continue
        ok = True
        for q in primes(n):
            a = 0; good = False
            while m % q ** a == 0:
                mod = m // q ** a
                if any(T % mod == pow(q, e, mod) for e in range(2 * m)): good = True; break
                a += 1
            if not good: ok = False; break
        if ok: out.add(T % w)
    return sorted(out)

def run(i, p, w):
    x = rows()[i]; v, k, lam = x["v"], x["k"], x["lam"]; n = k - lam
    ts = tan_w(p, w, n); assert any(math.gcd(t - 1, w) == 1 for t in ts)
    c = v // (p * w); q = 1; B = 2 * c; M = n
    A = alphabet(p, B); byw = {}
    for y in A: byw.setdefault(wt(p, y), []).append(y)
    orbs = []; seen = set()
    for u in range(w):
        if u not in seen:
            o = sorted({u * t % w for t in ts}); orbs.append(o); seen |= set(o)
    tot = (p - 1) * M; wvecs = []
    def rec(idx, rem, acc):
        if idx == len(orbs):
            if rem == 0: wvecs.append(list(acc))
            return
        for ww in byw:
            if len(orbs[idx]) * ww <= rem: acc.append(ww); rec(idx + 1, rem - len(orbs[idx]) * ww, acc); acc.pop()
    rec(0, tot, [])
    leaves = sum(math.prod(len(byw[ww]) for ww in wv) for wv in wvecs); found = 0; batch = []
    def flush():
        nonlocal found, batch
        if not batch: return
        Y = np.zeros((len(batch), w, p), dtype=np.int64)
        for b, ch in enumerate(batch):
            for o, y in zip(orbs, ch):
                for u in o: Y[b, u] = y
        ok = np.ones(len(batch), dtype=bool)
        for h in range(w):
            Yh = np.roll(Y, -h, axis=1)
            cs = [np.einsum("bwj,bwj->b", Y, np.roll(Yh, d, axis=2)) for d in range(p)]
            if h == 0: cs[0] = cs[0] - M
            for d in range(1, p): ok &= cs[d] == cs[0]
        found += int(ok.sum()); batch = []
    for wv in wvecs:
        for ch in itertools.product(*[byw[ww] for ww in wv]):
            batch.append(ch)
            if len(batch) >= 4000: flush()
    flush()
    return dict(T=len(ts), orbit_sizes=sorted(len(o) for o in orbs), c=c, B=B, M=M, leaves=leaves, channels=found)

if __name__ == "__main__":
    print("N6452", run("N6452", 3, 55), flush=True)
    print("N13189", run("N13189", 3, 77), flush=True)
