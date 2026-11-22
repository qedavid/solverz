"""Angle 1 list rows recomputed exactly: every weight-feasible orbit assignment of normalised lines y_w,
tested by the exact identity sum_w X(w) conj X(w+h) = M [h = 0] in Z[zeta_p] (coefficients c_d(h) - M[h=0][d=0]
constant in d). Independent of chan.py (own enumeration, integer arithmetic, no FFT)."""
import sys, math, itertools
import numpy as np
from common_ref import rows, primes, tan_units, selfconj
from w_rows import alphabet, wt

def run(i, cap=2_000_000):
    x = rows()[i]; v, k, lam = x["v"], x["k"], x["lam"]; n = k - lam
    res = []
    for p in primes(math.gcd(v, n)):
        if p == 2: continue
        for r in primes(v):
            if r == p or n % r == 0: continue
            ts = sorted({T % r for T in tan_units(p, r, n)}); L = len(ts)
            if L == 1: continue
            c = v // (p * r); q = p if (selfconj(p, r) and n % (p * p) == 0) else 1
            B = 2 * c // q; M = n // (q * q)
            if (2 * B + 1) ** (p - 1) > 20000: res.append((p, r, "CAP", "alphabet")); continue
            A = alphabet(p, B); byw = {}
            for y in A: byw.setdefault(wt(p, y), []).append(y)
            orbs = [[0]]; seen = {0}
            for w in range(1, r):
                if w not in seen:
                    o = sorted({w * t % r for t in ts}); orbs.append(o); seen |= set(o)
            tot = (p - 1) * M
            # weight vectors
            wvecs = []; nodes = [0]
            def rec(idx, rem, acc):
                nodes[0] += 1
                if len(wvecs) > 200000 or nodes[0] > 3_000_000: raise OverflowError
                if idx == len(orbs):
                    if rem == 0: wvecs.append(list(acc))
                    return
                sz = len(orbs[idx])
                for w in byw:
                    if sz * w <= rem:
                        acc.append(w); rec(idx + 1, rem - sz * w, acc); acc.pop()
            try: rec(0, tot, [])
            except (OverflowError, RecursionError): res.append((p, r, "CAP", "wvecs")); continue
            leaves = sum(math.prod(len(byw[w]) for w in wv) for wv in wvecs)
            if leaves > cap:
                res.append((p, r, "CAP", leaves)); continue
            found = 0; batch = []
            def flush():
                nonlocal found, batch
                if not batch: return
                Y = np.zeros((len(batch), r, p), dtype=np.int64)
                for b, ch in enumerate(batch):
                    for o, y in zip(orbs, ch):
                        for w in o: Y[b, w] = y
                ok = np.ones(len(batch), dtype=bool)
                for h in range(r):
                    Yh = np.roll(Y, -h, axis=1)
                    cs = [np.einsum("bwj,bwj->b", Y, np.roll(Yh, d, axis=2)) for d in range(p)]
                    if h == 0: cs[0] = cs[0] - M
                    for d in range(1, p): ok &= cs[d] == cs[0]
                found += int(ok.sum()); batch = []
            for wv in wvecs:
                for ch in itertools.product(*[byw[w] for w in wv]):
                    batch.append(ch)
                    if len(batch) >= 4000: flush()
            flush()
            res.append((p, r, c, q, B, M, L, "leaves", leaves, "channels", found))
    return res

if __name__ == "__main__":
    for i in sys.argv[1:]:
        print(i, run(i), flush=True)
