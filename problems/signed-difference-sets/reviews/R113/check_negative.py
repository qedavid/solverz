"""Negative controls with own code: q = 16, 32. Break the canonical balanced choice in several ways; also random unbalanced choices."""
import random, sys, numpy as np
from rgf import fwht, pds_params_direct
from rbuild import cells, random_balanced, build_set

rng = random.Random(7)
for e in (4, 5):
    q = 1 << e; n = 4 * q; r = n // 2 - 2; order = n * n
    F, K, lines, classes = cells(e)
    def spectrum(first, second):
        S = build_set(e, first, second, lines, classes)
        ind = np.zeros(order, dtype=np.int64); ind[S] = 1
        W = fwht(ind)
        return S, sorted(set(W[1:].tolist()))
    first, second = random_balanced(e, rng)
    S, sp = spectrum(first, second); assert sp == [r - n, r]
    # control 1: change the class of one first-kind line
    f1 = dict(first); i = next(iter(f1)); f1[i] = (f1[i] + 1) % 3
    S1, sp1 = spectrum(f1, second)
    # control 2: change the omitted class of one second-kind line
    s2 = dict(second); i = next(iter(s2)); s2[i] = (s2[i] + 1) % 3
    S2, sp2 = spectrum(first, s2)
    # control 3: move one second-kind line to the first kind
    f3 = dict(first); s3 = dict(second); i, o = s3.popitem(); f3[i] = o
    S3, sp3 = spectrum(f3, s3)
    # control 4: move one first-kind line to the second kind
    f4 = dict(first); s4 = dict(second); i, c = f4.popitem(); s4[i] = c
    S4, sp4 = spectrum(f4, s4)
    # control 5: swap the kinds completely wrong: a balanced choice with one class pair exchanged between two first-kind lines of different class is still balanced (must PASS)
    f5 = dict(first); ks = list(f5); a = ks[0]; b = next(k for k in ks if f5[k] != f5[a]); f5[a], f5[b] = f5[b], f5[a]
    S5, sp5 = spectrum(f5, second)
    print("q=%d: balanced %s | class changed %s | omitted class changed %s | second->first %s (|S|=%d) | first->second %s (|S|=%d) | classes swapped (still balanced) %s"
          % (q, sp, sp1, sp2, sp3, len(S3), sp4, len(S4), sp5)); sys.stdout.flush()
    if e == 5:
        k, lam, mu = pds_params_direct(S1, order)
        print("   q=32 control 1 by direct counting: |S|=%d, %d distinct counts in S, %d off S" % (k, len(lam), len(mu)))
    # random unbalanced with the right kind counts
    bad = 0; tot = 0
    for t in range(40 if e == 4 else 10):
        idx = list(range(q + 1)); rng.shuffle(idx)
        sec = {i: rng.randrange(3) for i in idx[:q // 2 - 1]}; fst = {i: rng.randrange(3) for i in idx[q // 2 - 1:]}
        bal = all(sum(1 for c in fst.values() if c == j) == 1 + sum(1 for o in sec.values() if o == j) for j in range(3))
        if bal:
            continue
        tot += 1
        _, spx = spectrum(fst, sec)
        bad += (spx != [r - n, r])
    print("   q=%d: %d random unbalanced choices with the right kind counts, %d fail the two-value test" % (q, tot, bad)); sys.stdout.flush()
