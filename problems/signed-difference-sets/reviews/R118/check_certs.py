"""Spot-check paper A's Table 2 certificates that extracted cleanly (mixed-radix indices, most significant first)."""
import itertools
CERTS = [  # (v,k,lam), moduli, P, N  (copied from the pdftotext extract)
    ((25, 12, 1), [5, 5], [1, 5, 11, 12, 14, 16, 17, 19, 20], [10, 22, 23]),
    ((27, 10, 1), [3, 3, 3], [1, 11, 13, 16, 17, 22, 24, 25], [5, 10]),
    ((27, 10, 1), [3, 9], [6, 7, 12, 16, 18, 21, 24, 25], [3, 15]),
    ((27, 14, 5), [3, 9], [0, 1, 3, 12, 14, 15, 16, 17, 18, 22, 23, 24, 26], [2]),
    ((32, 20, 4), [2, 2, 2, 2, 2], [2, 4, 6, 7, 8, 10, 11, 12, 13, 16, 17, 19, 20, 22, 25, 29], [15, 23, 28, 31]),
    ((32, 20, 4), [2, 16], [0, 1, 3, 4, 5, 6, 8, 11, 12, 14, 18, 19, 21, 25, 26, 27], [9, 13, 17, 29]),
    ((36, 11, 2), [3, 12], [2, 5, 9, 11, 13, 17, 18, 23, 34, 35], [29]),
    ((64, 18, 2), [2] * 6, [0, 5, 7, 8, 11, 24, 25, 27, 31, 32, 33, 37, 41, 47, 52], [4, 39, 49]),
    ((64, 18, 2), [8, 8], [9, 14, 15, 16, 20, 25, 27, 28, 31, 41, 42, 43, 50, 54, 56], [13, 45, 57]),
]
for (v, k, lam), ms, P, N in CERTS:
    els = list(itertools.product(*[range(m) for m in ms]))
    def idx(t):
        x = 0
        for a, m in zip(t, ms):
            x = x * m + a
        return x
    D = [0] * v
    for i in P: D[i] = 1
    for i in N: D[i] = -1
    add = lambda a, b: idx(tuple((x + y) % m for x, y, m in zip(els[a], els[b], ms)))
    cors = {sum(D[g] * D[add(g, y)] for g in range(v)) for y in range(1, v)}
    print((v, k, lam), ms, "k ok" if len(P) + len(N) == k else "k BAD", "autocorr", cors, "OK" if cors == {lam} else "FAIL")
