"""N3806 value lists: exhaustive {alpha in Z[zeta_w] : alpha conj(alpha) = 100} for w = 4, 8 (power basis of length
phi(w), orthogonal for the trace form, so sum c_i^2 = 100), compared with sct.n100_list (reduced mod x^(w/2)+1)."""
import itertools, sct
def reduce(c, w):                       # Z[x]/(x^(w/2)+1), w a power of 2 >= 4
    h = w // 2; r = [0] * h
    for i, x in enumerate(c):
        i %= w
        if i < h: r[i] += x
        else: r[i - h] -= x
    return tuple(r)
def norm_ok(c, w):
    h = w // 2; cc = [0] * w
    for i, x in enumerate(c): cc[(-i) % w] += x
    return reduce(sct.mul(list(c) + [0] * (w - len(c)), cc, w), w) == tuple([100] + [0] * (h - 1))
for w in (4, 8):
    h = w // 2; found = set()
    for c in itertools.product(range(-10, 11), repeat=h):
        if sum(x * x for x in c) == 100 and norm_ok(c, w): found.add(tuple(c))
    mine = {reduce(a, w) for a in sct.n100_list(w)}
    print('w', w, 'exhaustive', len(found), 'hand list', len(mine), 'equal', found == mine)
