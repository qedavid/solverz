# Controls: on every stored object with Sylow-3 = Z3 x Z3: verify the SDS identity, then per coset of E check
# A1 (each line direction: parallel sums congruent mod 3), (Delta, N) on the table, and the per-line budgets
# sum_w |x_L(w)|^2 = n' for each of the 4 lines, sum Delta = s/3, sum Delta^2 = n' + lam.
import sys, math, itertools, collections
TAB = {0: (0, 2, 3, 4), 1: (1, 2, 3, 4), 2: (1,), 3: (0,)}
def nu(p, x):
    c = 0
    while x % p == 0: x //= p; c += 1
    return c
def selfconj(p, m):
    if m <= 2: return True
    y = p % m
    for _ in range(m + 1):
        if y == m - 1: return True
        y = y * p % m
    return False
def load(path):
    lines = open(path).read().split("\n")
    head = lines[0]; g, par = head.split(" ", 1)
    grp = [int(x) for x in g.replace("C", "").split("x")]
    v, k, lam = [int(x) for x in par.strip("()").split(",")]
    D = {}
    for ln in lines[1:]:
        if not ln.strip(): continue
        *c, sg = ln.split(); D[tuple(int(x) for x in c)] = 1 if sg == "+" else -1
    return grp, v, k, lam, D
def check(path):
    grp, v, k, lam, D = load(path); n = k - lam
    assert len(D) == k
    elems = list(itertools.product(*[range(g) for g in grp]))
    def add(a, b): return tuple((x + y) % m for x, y, m in zip(a, b, grp))
    def neg(a): return tuple((-x) % m for x, m in zip(a, grp))
    # SDS identity
    for g in elems:
        c = sum(D[x] * D.get(add(x, g), 0) for x in D)
        want = k if all(z == 0 for z in g) else lam
        if c != want: return "%s NOT AN SDS at %s: %d != %d" % (path, g, c, want)
    tri = [i for i, gg in enumerate(grp) if gg % 3 == 0]
    e1 = tuple(grp[i] // 3 if i == tri[0] else 0 for i in range(len(grp)))
    e2 = tuple(grp[i] // 3 if i == tri[1] else 0 for i in range(len(grp)))
    expW = math.lcm(*[gg // 3 ** nu(3, gg) for gg in grp]); sc = selfconj(3, expW)
    def mul(a, t): return tuple((x * t) % m for x, m in zip(a, grp))
    E = [add(mul(e1, a), mul(e2, b)) for a in range(3) for b in range(3)]
    seen = set(); off = 0; stats = collections.Counter(); budget = [0, 0, 0, 0]; sD = 0; sD2 = 0; cos = 0; modfail = 0
    for x in elems:
        if x in seen: continue
        cos += 1
        f = {}
        for a in range(3):
            for b in range(3):
                y = add(x, add(mul(e1, a), mul(e2, b))); seen.add(y); f[(a, b)] = D.get(y, 0)
        S = sum(f.values()); w = sum(abs(z) for z in f.values())
        Ls = []
        good = True
        for (u, t) in [(1, 0), (0, 1), (1, 1), (1, 2)]:
            l = [0, 0, 0]
            for (a, b), val in f.items(): l[(u * a + t * b) % 3] += val
            if not (l[0] % 3 == l[1] % 3 == l[2] % 3): good = False
            Ls.append(l)
        if not good: modfail += 1; continue
        d = S // 3; Nl = []
        for i, l in enumerate(Ls):
            nm = l[0] ** 2 + l[1] ** 2 + l[2] ** 2 - l[0] * l[1] - l[1] * l[2] - l[0] * l[2]
            assert nm % 9 == 0; Nl.append(nm // 9); budget[i] += nm // 9
        N = sum(Nl)
        if N not in TAB[abs(d)] or w != d * d + 2 * N: off += 1
        stats[(d, N)] += 1; sD += d; sD2 += d * d
    s = sum(D.values())
    res = "%s %s (%d,%d,%d) n=%d sc=%s cosets=%d modfail=%d off=%d" % (path.split('/')[-1], grp, v, k, lam, n, sc, cos, modfail, off)
    if modfail == 0 and n % 9 == 0:
        n1 = n // 9
        res += " | budgets=%s (n'=%d) sumD=%d (s/3=%s) sumD2=%d (n'+lam=%d)" % (budget, n1, sD, s / 3, sD2, n1 + lam)
    return res + " " + str(dict(stats))
for p in sys.argv[1:]: print(check(p)); sys.stdout.flush()
