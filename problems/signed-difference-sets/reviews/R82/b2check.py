"""B1/B2 without multipliers.  (1) every y in {-1,0,1}^p whose element a has a*conj(a) = 4: does y take both signs?
(2) all Y in Z[zeta_p][Z_r] with Y Y* = 4 and entries in the {0,+-1} alphabet, support containing 0 (translation):
is every solution a single entry?"""
import itertools, sys, collections
from zp import *
def is4(a, p):
    z = mul(a, conj(a, p), p); d = [z[i] - (4 if i == 0 else 0) for i in range(p)]
    return len(set(d)) == 1
for p in (5, 7):
    bad = 0; cnt = 0; shapes = collections.Counter()
    for y in itertools.product((-1, 0, 1), repeat=p):
        if is4(y, p):
            cnt += 1
            if not (1 in y and -1 in y): bad += 1; shapes[y] += 1
    print('p', p, 'reps in box with |a|^2 = 4:', cnt, 'without both signs:', bad, list(shapes)[:4])
def search(p, r):
    A = alphabet(p, 1); budget = (p - 1) * 4
    elems = sorted(A.items(), key=lambda t: t[1])
    sols = []; multi = 0
    for size in range(1, budget // (p - 1) + 1):
        for rest in itertools.combinations(range(1, r), size - 1):
            S = (0,) + rest
            dc = collections.Counter((a - b) % r for a in S for b in S if a != b)
            if any(c == 1 for c in dc.values()): continue
            def rec(i, rem, Y):
                nonlocal multi
                if i == len(S):
                    if rem == 0 and is_scalar(Y, r, p, 4):
                        sols.append(dict(Y))
                    return
                for a, N in elems:
                    if N > rem - (p - 1) * (len(S) - i - 1): break
                    Y[S[i]] = a; rec(i + 1, rem - N, Y); del Y[S[i]]
            rec(0, budget, {})
    sizes = collections.Counter(len(Y) for Y in sols)
    print('p', p, 'Z_%d' % r, 'solutions with 0 in support:', len(sols), 'by support size:', dict(sizes))
search(5, 17); search(7, 5); search(5, 11); search(5, 13); search(7, 11)
