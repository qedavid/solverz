# Independent recomputation of A1: f: Z3^2 -> {0,+-1}; condition: for every nontrivial character psi of Z3^2,
# psi(f) is divisible by 3 in Z[w] (equivalent to: parallel line sums congruent mod 3 in each direction).
# Computes (sum f, |supp f|, N) with N = sum over the 4 character classes of |psi(f)/3|^2, using exact Eisenstein ints.
import itertools, collections
pts = [(a, b) for a in range(3) for b in range(3)]
# characters psi_{(u,v)}(a,b) = w^{ua+vb}; representatives of the 4 classes {psi, conj psi}
reps = [(1, 0), (0, 1), (1, 1), (1, 2)]
def ev(f, u, v):
    # element of Z[w] as (x, y) meaning x + y w, w^2 = -1 - w
    c = [0, 0, 0]
    for val, (a, b) in zip(f, pts): c[(u * a + v * b) % 3] += val
    return (c[0] - c[2], c[1] - c[2])
def norm(z): x, y = z; return x * x - x * y + y * y
def div3(z): return z[0] % 3 == 0 and z[1] % 3 == 0
res = collections.Counter(); cnt = 0; bylinecheck = 0
for f in itertools.product((-1, 0, 1), repeat=9):
    zs = [ev(f, u, v) for (u, v) in reps]
    ok = all(div3(z) for z in zs)
    # cross-check with the line-sum formulation
    ok2 = True
    for (u, v) in reps:
        l = [0, 0, 0]
        for val, (a, b) in zip(f, pts): l[(u * a + v * b) % 3] += val
        if not (l[0] % 3 == l[1] % 3 == l[2] % 3): ok2 = False
    assert ok == ok2
    if not ok: continue
    cnt += 1
    S = sum(f); w = sum(abs(x) for x in f)
    assert S % 3 == 0
    N = sum(norm(z) // 9 for z in zs)
    assert all(norm(z) % 9 == 0 for z in zs)
    D = S // 3
    assert w == D * D + 2 * N, (f, w, D, N)
    res[(abs(D), N)] += 1
print("functions passing:", cnt)
tab = collections.defaultdict(set)
for (d, N), c in sorted(res.items()): tab[d].add(N); print(" |Delta|=%d N=%d count=%d" % (d, N, c))
print({d: sorted(s) for d, s in tab.items()})
