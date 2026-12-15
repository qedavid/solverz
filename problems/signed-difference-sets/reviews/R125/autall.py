"""Enumerate Aut of each known (32,15,6,7,4,8) DDG (cap), then search for a regular abelian subgroup
(an abelian Cayley representation); also report regular subgroups up to isomorphism invariants."""
import sys, itertools
lines = [l.strip() for l in open(sys.argv[1]) if l.strip()]
cnt = int(lines[0]); rows = lines[1:]
CAP = 2_000_000
n = 32
for gi in range(cnt):
    A = [[int(c) for c in rows[gi*32 + i]] for i in range(32)]
    cn = [[sum(A[i][t] * A[j][t] for t in range(n)) for j in range(n)] for i in range(n)]
    M = [[(A[i][j], cn[i][j]) for j in range(n)] for i in range(n)]
    auts = []
    def extend(f, used):
        if len(auts) >= CAP: return
        if len(f) == n: auts.append(tuple(f)); return
        i = len(f)
        for j in range(n):
            if not used[j] and all(M[i][a] == M[j][f[a]] for a in range(i)):
                f.append(j); used[j] = True; extend(f, used); f.pop(); used[j] = False
    extend([], [False]*n)
    print(f"graph {gi}: |Aut| = {len(auts)}{' (capped)' if len(auts) >= CAP else ''}", flush=True)
    autset = set(auts)
    ident = tuple(range(n))
    fpf = [p for p in auts if all(p[x] != x for x in range(n))]
    def comp(p, q): return tuple(p[q[x]] for x in range(n))  # p after q
    def order(p):
        k, q = 1, p
        while q != ident: q = comp(p, q); k += 1
        return k
    by_image = {}
    for p in fpf: by_image.setdefault(p[0], []).append(p)
    print(f"  fixed-point-free: {len(fpf)}", flush=True)
    # regular subgroups: search closed sets R with R(0) bijective; abelian ones flagged
    found = {}
    def search(R, need):
        # R: dict image0 -> perm, closed under composition so far; need: next vertex not yet covered
        if len(R) == n:
            key = frozenset(R.values())
            if key in found: return
            ab = all(comp(p, q) == comp(q, p) for p in R.values() for q in R.values())
            ords = sorted(order(p) for p in R.values())
            found[key] = (ab, ords)
            return
        v = min(x for x in range(n) if x not in R)
        for p in by_image.get(v, []):
            # add p and close
            newR = dict(R); queue = [p]; ok = True
            while queue and ok:
                q = queue.pop()
                if q[0] in newR:
                    if newR[q[0]] != q: ok = False
                    continue
                newR[q[0]] = q
                for r in list(newR.values()):
                    for s in (comp(q, r), comp(r, q)):
                        if s[0] in newR:
                            if newR[s[0]] != s: ok = False; break
                        else: queue.append(s)
                    if not ok: break
            if ok and all(q == ident or all(q[x] != x for x in range(n)) for q in newR.values()):
                search(newR, None)
    if len(auts) < CAP:
        search({0: ident}, None)
        nab = sum(1 for ab, _ in found.values() if ab)
        print(f"  regular subgroups: {len(found)}, abelian: {nab}")
        from collections import Counter
        print("  order profiles:", Counter((ab, tuple(Counter(o).items())) for ab, o in found.values()))
