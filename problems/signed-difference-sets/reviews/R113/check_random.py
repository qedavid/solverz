"""Random balanced choices for e = 1..5 (m = 3..7), own field representation; Walsh spectrum and direct difference counts."""
import random, sys, numpy as np
from rgf import fwht, pds_params_direct, nl_params
from rbuild import cells, random_balanced, build_set

rng = random.Random(20261130)
for e in (1, 2, 3, 4, 5):
    q = 1 << e; n = 4 * q; r = n // 2 - 2; order = n * n
    F, K, lines, classes = cells(e)
    trials = {1: 6, 2: 30, 3: 30, 4: 10, 5: 3}[e]
    for t in range(trials):
        first, second = random_balanced(e, rng)
        S = build_set(e, first, second, lines, classes)
        ind = np.zeros(order, dtype=np.int64); ind[S] = 1
        W = fwht(ind)
        walsh = sorted(set(W[1:].tolist()))
        ok_w = (W[0] == r * (n + 1)) and walsh == [r - n, r]
        direct = None
        if t < {1: 6, 2: 5, 3: 5, 4: 2, 5: 1}[e]:
            k, lam, mu = pds_params_direct(S, order)
            direct = (k, sorted(lam), sorted(mu))
            v, kk, l0, m0 = nl_params(n, r)
            assert direct == (kk, [l0], [m0]), (e, t, direct)
        assert ok_w, (e, t, walsh)
    print("e=%d m=%d modulus(big)=0x%x modulus(16)=0x%x trials=%d: all Walsh off 0 = %s, |S| = %d, NL params %s, last direct %s"
          % (e, e + 2, F.mod, K.mod, trials, [r - n, r], r * (n + 1), nl_params(n, r), direct)); sys.stdout.flush()
