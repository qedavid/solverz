"""Exhaustive test of C56's lemma on ZMod 21 (p = 7, e = 3): no integer f with autocorrelation 7[g=0] + mu.
s^2 = 7(1 + 3 mu) forces mu = (7 m^2 - 1)/3; m = 1 (mu = 2: sum 7, sum sq 9), m = 2 (mu = 9: sum 14, sum sq 16).
Every integer vector with those two moments is enumerated (types below); a positive control runs the same code on
the Singer set (21, 5, 1) (n = 4, not prime) to show the checker finds real solutions."""
import itertools, numpy as np
N = 21
def autoc(F):  # F: (batch, N) int -> (batch, N) autocorrelation
    return np.stack([(F * np.roll(F, -g, axis=1)).sum(1) for g in range(N)], 1)
def scan(spec, p, mu):
    """spec: list of (value, count); enumerate placements of the non-unit entries and the +1 block."""
    found = 0
    vals = [v for v, c in spec for _ in range(c)]
    for pos in itertools.combinations(range(N), len(vals)):
        for perm in set(itertools.permutations(vals)):
            pass
    return found
def enum(special, ones):
    """special: tuple of non-(+1) values; ones: number of +1 entries. Yields vectors in batches."""
    out = []
    for sp in itertools.permutations(range(N), len(special)):
        if len(special) == 2 and special[0] == special[1] and sp[0] > sp[1]: continue
        rest = [x for x in range(N) if x not in sp]
        for S in itertools.combinations(rest, ones):
            f = np.zeros(N, np.int64); f[list(S)] = 1
            for x, val in zip(sp, special): f[x] = val
            out.append(f)
            if len(out) == 200000: yield np.array(out); out = []
    if out: yield np.array(out)
def test(special, ones, n, mu):
    target = np.full(N, mu); target[0] += n
    hits = 0; tot = 0
    for B in enum(special, ones):
        A = autoc(B); tot += len(B)
        hits += int((A == target).all(1).sum())
    return tot, hits
# positive control: (21,5,1) Singer set {3,6,7,12,14} has autocorrelation 4[g=0]+1
f = np.zeros(N, np.int64); f[[3, 6, 7, 12, 14]] = 1
print('control Singer (21,5,1):', (autoc(f[None])[0] == np.array([5] + [1] * 20)).all())
print('control enumeration finds it:', test((), 5, 4, 1)[1] > 0)
for special, ones, mu in [((2,), 5, 2), ((-1,), 8, 2), ((2,), 12, 9), ((-1,), 15, 9)]:
    print('p=7 mu=%d special=%s ones=%d -> (vectors, hits) =' % (mu, special, ones), test(special, ones, 7, mu))
