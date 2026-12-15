"""Re-derive graph 1's Aut (|Aut| = 32 = regular) and count non-commuting pairs and the centre."""
import sys
lines = [l.strip() for l in open(sys.argv[1]) if l.strip()]
rows = lines[1:]; n = 32
for gi in range(2):
    A = [[int(c) for c in rows[gi*32 + i]] for i in range(32)]
    auts = []
    def ext(f, used):
        if len(f) == n: auts.append(tuple(f)); return
        i = len(f)
        for j in range(n):
            if not used[j] and all(A[i][a] == A[j][f[a]] for a in range(i)):
                f.append(j); used[j] = True; ext(f, used); f.pop(); used[j] = False
    ext([], [False]*n)
    comp = lambda p, q: tuple(p[q[x]] for x in range(n))
    fpf = [p for p in auts if all(p[x] != x for x in range(n))] + [tuple(range(n))]
    # the regular subgroup found earlier = closure; for |Aut|=32 it is Aut itself; otherwise take the FPF set if closed
    R = fpf if len(fpf) == 32 and all(comp(p, q) in set(fpf) for p in fpf for q in fpf) else None
    print(gi, len(auts), len(fpf), R is not None)
    if R:
        nc = sum(1 for p in R for q in R if comp(p, q) != comp(q, p))
        Z = [p for p in R if all(comp(p, q) == comp(q, p) for q in R)]
        print("  non-commuting ordered pairs:", nc, " |centre|:", len(Z))
        # check graph = Cay(R, S) with S = {r : A[0][r(0)] = 1}
        S = [r for r in R if A[0][r[0]] == 1]
        ok = all(A[r[0]][s[0]] == (1 if any(comp(r, t) == s for t in S) else 0) for r in R for s in R if r != s)
        print("  Cayley check:", ok, "|S| =", len(S))
