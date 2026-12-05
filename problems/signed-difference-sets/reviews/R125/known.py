"""Check the 2 known (32,15,6,7,4,8) DDGs from Panasenko-Shalaginov's table: DDG parameters,
class partition, vertex orbits of Aut (existence of an automorphism 0 -> v by backtracking)."""
import sys
lines = [l.strip() for l in open(sys.argv[1]) if l.strip()]
cnt = int(lines[0]); rows = lines[1:]
graphs = [[[int(c) for c in rows[g*32 + i]] for i in range(32)] for g in range(cnt)]
sys.setrecursionlimit(10000)
for gi, A in enumerate(graphs):
    n = 32
    assert all(A[i][j] == A[j][i] and A[i][i] == 0 for i in range(n) for j in range(n))
    deg = {sum(r) for r in A}
    cn = [[sum(A[i][t] * A[j][t] for t in range(n)) for j in range(n)] for i in range(n)]
    vals = {cn[i][j] for i in range(n) for j in range(n) if i != j}
    cls0 = sorted([0] + [j for j in range(1, n) if cn[0][j] == 6])
    classes = {tuple(sorted([i] + [j for j in range(n) if j != i and cn[i][j] == 6])) for i in range(n)}
    print(f"graph {gi}: degrees {deg}, common-neighbour values {vals}, classes {len(classes)} sizes {[len(c) for c in classes]}")
    # invariant matrix: (adjacency, same class)
    M = [[(A[i][j], cn[i][j]) for j in range(n)] for i in range(n)]
    def extend(f, used):
        if len(f) == n: return True
        i = len(f)  # map vertex i
        for j in range(n):
            if used[j]: continue
            if all(M[i][a] == M[j][f[a]] for a in range(i)) and M[i][i] == M[j][j]:
                # cheap refinement: number of neighbours among mapped vertices equal (implied above)
                f.append(j); used[j] = True
                if extend(f, used): return True
                f.pop(); used[j] = False
        return False
    orbit0 = []
    for v in range(n):
        # automorphism with 0 -> v: relabel so vertex 0 is first; extend in order 0..n-1
        f = [v]; used = [False]*n; used[v] = True
        if extend(f, used): orbit0.append(v)
    print(f"  orbit of vertex 0 under Aut: size {len(orbit0)}")
