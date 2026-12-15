"""Pattern B of z33.py with tighter pruning: +2 at 0, -1 at m (m = 1..32), eleven +1 elsewhere, a a* = 12 + 4G on Z_33.
At the end ac(g) = pp(g) - a(m+g) - a(m-g) + [m+g or m-g is m: never] must be 4, so pp(g) = 4 + a(m+g) + a(m-g)
(pp = positive-positive part); while searching, unknown positions count as at most 1."""
import time
v, TGT = 33, 4
sols = []; t0 = time.time()
for m in range(1, v):
    a = [0] * v; a[0] = 2; a[m] = -1
    pp = [0] * v
    decided = [False] * v; decided[0] = True; decided[m] = True
    pos_list = [0]
    def bound(g, cur):
        b = TGT
        for x in ((m + g) % v, (m - g) % v):
            b += a[x] if (decided[x] or x < cur) else 1
        return b
    def dfs(cur, left):
        if left == 0:
            c = [sum(a[x] * a[(x + g) % v] for x in range(v)) for g in range(v)]
            if all(c[g] == TGT for g in range(1, v)): sols.append((m, list(a)))
            return
        if cur >= v: return
        if decided[cur]: dfs(cur + 1, left); return
        if v - cur < left: return
        # place +1 at cur
        a[cur] = 1; ch = []; ok = True
        for y in pos_list:
            d = (cur - y) % v; w = a[y]
            pp[d] += w; pp[v - d] += w; ch.append((d, w))
        pos_list.append(cur)
        for g in range(1, v):
            if pp[g] > bound(g, cur + 1): ok = False; break
        if ok: dfs(cur + 1, left - 1)
        pos_list.pop()
        for d, w in ch: pp[d] -= w; pp[v - d] -= w
        a[cur] = 0
        # leave cur empty (decided as 0 for the bound once passed)
        dfs(cur + 1, left)
    dfs(1, 11)
print('pattern B solutions', len(sols), round(time.time() - t0), 's')
for s in sols[:3]: print(s)
