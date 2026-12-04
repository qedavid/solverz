"""C80 independent join search. Y : U x Z_r -> Z, symmetric in u, constant on {0}, QR, NQR of Z_r (C9 fixed translate),
with |Y^(chi)|^2 = q^2 for chi != 1 and sum = sigma*s. Per character psi of U the triple (A,B,C) of channel values on the
three classes satisfies x^2 - x y + y^2 (1+r)/4 = q^2 (x = A - C, y = B - C; r = 3 mod 4) and A + m(B + C) = target;
then every contraction to a quotient of U must be integral (DFS over characters, subgroup tests). Own code."""
import sys, itertools, math
sys.path.insert(0, '.')
def triples(q, r, target):
    assert r % 4 == 3
    m = (r - 1) // 2; c = (1 + r) // 4; out = []
    Y = int(2 * q / math.sqrt(4 * c - 1)) + 2
    for y in range(-Y, Y + 1):
        # x^2 - x y + c y^2 - q^2 = 0
        disc = y * y - 4 * (c * y * y - q * q)
        if disc < 0: continue
        sd = math.isqrt(disc)
        if sd * sd != disc: continue
        for x in {(y + sd) // 2, (y - sd) // 2}:
            if (y + sd) % 2 and (y - sd) % 2: continue
            if x * x - x * y + c * y * y != q * q: continue
            num = target - x - m * y
            if num % r: continue
            C = num // r
            out.append((x + C, y + C, C))
    return sorted(set(out))
def setup(us):
    U = list(itertools.product(*[range(m) for m in us]))
    idx = {u: i for i, u in enumerate(U)}
    def re_psi(a, u):
        ang = 2 * math.pi * sum(ai * ui / mi for ai, ui, mi in zip(a, u, us))
        return int(round(math.cos(ang)))
    T = [[re_psi(a, u) for u in U] for a in U]
    neg = [idx[tuple((-x) % m for x, m in zip(a, us))] for a in U]
    add = [[idx[tuple((x + y) % m for x, y, m in zip(a, b, us))] for b in U] for a in U]
    subs = set()
    for gens in itertools.chain.from_iterable(itertools.combinations(range(len(U)), n) for n in range(1, 4)):
        S = {0}
        while True:
            S2 = S | {add[s][g] for s in S for g in gens}
            if S2 == S: break
            S = S2
        if len(S) > 1: subs.add(frozenset(S))
    return U, T, neg, sorted(subs, key=len)
def search(us, r, q, s, limit=10**7):
    U, T, neg, subs = setup(us); N = len(U)
    reps = [a for a in range(N) if a <= neg[a]]
    lists = {a: triples(q, r, s if a == 0 else q) + (triples(q, r, -q) if a else []) for a in reps}
    order = [0]; left = set(reps) - {0}
    def done(S): return {x for x in S} | {neg[x] for x in S}
    while left:
        cov = done(order)
        best = max(sorted(left), key=lambda a: (sum(1 for H in subs if H <= cov | done([a]) and not H <= cov), -len(lists[a])))
        order.append(best); left.remove(best)
    tests = []  # tests[i]: subgroups completed exactly when order[:i+1] assigned
    for i in range(len(order)):
        cov, prev = done(order[:i + 1]), done(order[:i])
        tests.append([sorted(H) for H in subs if H <= cov and not H <= prev] + ([list(range(N))] if i == len(order) - 1 and len(cov) == N and not any(len(H) == N for H in subs) else []))
    V = [None] * N; sols = []; nodes = [0]
    def ok(H):
        h = len(H)
        for u in range(N):
            for c in range(3):
                if sum(T[a][u] * V[a][c] for a in H) % h: return False
        return True
    def dfs(i):
        nodes[0] += 1
        if i == len(order):
            sols.append(tuple(V)); return len(sols) >= limit
        a = order[i]
        for t in lists[a]:
            V[a] = t; V[neg[a]] = t
            if all(ok(H) for H in tests[i]) and dfs(i + 1): return True
        V[a] = None; V[neg[a]] = None
        return False
    dfs(0)
    return sols, nodes[0], {a: len(lists[a]) for a in reps}
def to_Y(us, sol):
    U, T, neg, subs = setup(us); N = len(U)
    return [[sum(T[a][u] * sol[a][c] for a in range(N)) // N for c in range(3)] for u in range(N)]
