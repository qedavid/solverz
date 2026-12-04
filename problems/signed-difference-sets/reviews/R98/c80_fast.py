"""c80_join.search split by the sign pattern of the U-contraction: Z^(psi) = A+m(B+C) = eps_psi q (psi != 0), sigma s
(psi = 0); Z = contraction of Y to U must be integral, which filters the patterns first. Same tests otherwise."""
import sys, itertools, time; sys.path.insert(0, '.')
from c80_join import triples, setup
def search_fast(us, r, q, s):
    U, T, neg, subs = setup(us); N = len(U); m = (r - 1) // 2
    reps = [a for a in range(N) if a <= neg[a]]; nz = [a for a in reps if a]
    order = [0]; left = set(nz)
    done = lambda S: set(S) | {neg[x] for x in S}
    while left:
        cov = done(order)
        best = max(sorted(left), key=lambda a: sum(1 for H in subs if H <= cov | done([a]) and not H <= cov))
        order.append(best); left.remove(best)
    tests = []
    for i in range(len(order)):
        cov, prev = done(order[:i + 1]), done(order[:i])
        tests.append([sorted(H) for H in subs if H <= cov and not H <= prev] + ([list(range(N))] if len(cov) == N and len(prev) < N and not any(len(H) == N for H in subs) else []))
    pos, negl, zero = {}, {}, triples(q, r, s)
    for a in nz: pos[a], negl[a] = triples(q, r, q), triples(q, r, -q)
    total = 0; patterns = 0; nodes = [0]
    for eps in itertools.product((1, -1), repeat=len(nz)):
        E = dict(zip(nz, eps)); E[0] = None
        # contraction to U integral?  16 Z(u) = s + q * sum_{psi != 0} eps_psi Re psi(u) (conjugates counted twice)
        okZ = all((s + q * sum(E[a if a <= neg[a] else neg[a]] * T[a][u] for a in range(1, N))) % N == 0 for u in range(N))
        if not okZ: continue
        patterns += 1
        lists = {0: zero}; lists.update({a: (pos[a] if E[a] == 1 else negl[a]) for a in nz})
        # the tests depend on the triples mod N only: keep one triple per residue class (exact reduction)
        lists = {a: list({tuple(x % N for x in t): t for t in L}.values()) for a, L in lists.items()}
        V = [None] * N; found = [0]
        def ok(H):
            h = len(H)
            return all(sum(T[a][u] * V[a][c] for a in H) % h == 0 for u in range(N) for c in range(3))
        def dfs(i):
            nodes[0] += 1
            if i == len(order): found[0] += 1; return
            a = order[i]
            for t in lists[a]:
                V[a] = t; V[neg[a]] = t
                if all(ok(H) for H in tests[i]): dfs(i + 1)
            V[a] = None; V[neg[a]] = None
        dfs(0); total += found[0]
    return total, patterns, nodes[0]
if __name__ == '__main__':
    from c80_rows import c80_rows
    only = set(sys.argv[1:]); seen = {}
    for d in c80_rows():
        if only and d['id'] not in only: continue
        key = (tuple(d['us']), d['r'], d['q'], d['s0'])
        if key not in seen:
            t0 = time.time()
            seen[key] = [(sg,) + search_fast(d['us'], d['r'], d['q'], sg * d['s0']) for sg in (1, -1)]
            print(key, '(sigma, joins, sign patterns, nodes):', seen[key], '%.0fs' % (time.time() - t0), flush=True)
        print(d['id'], 'joins found:', sum(x[1] for x in seen[key]), flush=True)
