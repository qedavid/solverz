"""Exact Fincke-Pohst on branch lattices exported by `indep89 export` (rational arithmetic, no floats deciding).
Per branch: (1) every reduced basis vector b (first h coords) satisfies the branch system mod q (b in L), the last
coord is W*sum(b), y0 satisfies the affine system, and |det B_h| = q^rank, so B generates L = {Y : Y mod q solves
the linear system}; (2) every integer x with ||xB - t||^2 <= S is enumerated exactly (t = (-y0, W(s - sum y0))),
each leaf checked against C3 demands. Prints per task: NONE / FOUND / CUT and node count.
Usage: python exact_fp.py <export file> [node cap]"""
from fractions import Fraction as Fr
import math, sys

def det_int(M):
    n = len(M); A = [r[:] for r in M]; sign, prev = 1, 1
    for k in range(n - 1):
        if A[k][k] == 0:
            for i in range(k + 1, n):
                if A[i][k]:
                    A[k], A[i] = A[i], A[k]; sign = -sign; break
            else:
                return 0
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    return sign * A[n - 1][n - 1]

def coords(shape, x):
    c = []
    for m in reversed(shape):
        c.append(x % m); x //= m
    return c[::-1]

def index(shape, c):
    x = 0
    for a, m in zip(c, shape): x = x * m + a % m
    return x

class Branch:
    def __init__(self, task, sys_rows, y0, W, B):
        self.t, self.S, self.y0, self.W, self.B = task, sys_rows, y0, W, B

def check_and_enum(task, br, cap, state):
    q, c, s, S, target, shape, add = task
    h = len(br.y0)
    # (1) lattice checks
    for p, row in br.S:
        assert row[p] == 1
        assert sum(row[j] * br.y0[j] for j in range(h)) % q == row[h] % q, "y0 not affine solution"
    for b in br.B:
        assert b[h] == br.W * sum(b[:h]), "embedding coordinate"
        for p, row in br.S:
            assert sum(row[j] * b[j] for j in range(h)) % q == 0, "basis vector not in L"
    r = len(br.S)
    assert abs(det_int([b[:h] for b in br.B])) == q ** r, "B does not generate L"
    # (2) exact LDL of the Gram matrix
    n = len(br.B)
    G = [[sum(x * y for x, y in zip(br.B[i], br.B[j])) for j in range(n)] for i in range(n)]
    mu = [[Fr(0)] * n for _ in range(n)]; D = [Fr(0)] * n
    for i in range(n):
        for j in range(i):
            mu[i][j] = (G[i][j] - sum(mu[i][l] * mu[j][l] * D[l] for l in range(j))) / D[j]
        D[i] = G[i][i] - sum(mu[i][l] ** 2 * D[l] for l in range(i))
        assert D[i] > 0
    tv = [-a for a in br.y0] + [br.W * (s - sum(br.y0))]
    tb = [sum(x * y for x, y in zip(tv, br.B[i])) for i in range(n)]
    tbs = [Fr(0)] * n
    for i in range(n):
        tbs[i] = tb[i] - sum(mu[i][j] * tbs[j] for j in range(i))
    ct = [tbs[i] / D[i] for i in range(n)]
    x = [0] * n
    R = Fr(S)
    def leaf():
        y = br.y0[:]
        for i in range(n):
            if x[i]:
                for k in range(h): y[k] += x[i] * br.B[i][k]
        if sum(y) != s or sum(v * v for v in y) != S or any(abs(v) > c for v in y): return None
        for g in range(1, h):
            if sum(y[a] * y[add[a][g]] for a in range(h)) != target: return None
        return y
    def go(i, dist):
        state["nodes"] += 1
        if state["nodes"] > cap: raise TimeoutError
        cen = ct[i] - sum(mu[j][i] * x[j] for j in range(i + 1, n))
        T = (R - dist) / D[i]
        if T < 0: return None
        xf = math.floor(float(cen) - math.sqrt(float(T))) - 2
        while xf >= cen or (xf - cen) ** 2 <= T: xf -= 1  # exact: strictly left of the interval
        xf += 1
        while (xf - cen) ** 2 > T and xf < cen: xf += 1
        while (xf - cen) ** 2 <= T:
            x[i] = xf
            d2 = dist + (xf - cen) ** 2 * D[i]
            y = leaf() if i == 0 else go(i - 1, d2)
            if y is not None: return y
            xf += 1
        x[i] = 0
        return None
    return go(n - 1, Fr(0))

def main():
    path = sys.argv[1]; cap = int(float(sys.argv[2])) if len(sys.argv) > 2 else 10 ** 7
    tasks, cur = [], None
    for line in open(path):
        f = line.split()
        if not f: continue
        if f[0] == "T":
            shape = [int(z) for z in f[7].split(",")]
            h = math.prod(shape)
            cx = [coords(shape, a) for a in range(h)]
            add = [[index(shape, [u + w for u, w in zip(cx[a], cx[g])]) for g in range(h)] for a in range(h)]
            cur = [f[1], (int(f[2]), int(f[3]), int(f[4]), int(f[5]), int(f[6]), shape, add), []]
            tasks.append(cur)
        elif f[0] == "B":
            cur[2].append(None if len(f) > 2 else Branch(None, [], None, None, []))
        elif f[0] == "S":
            br = cur[2][-1]; br.S.append((int(f[1]), [int(z) for z in f[2:]]))
        elif f[0] == "Y":
            cur[2][-1].y0 = [int(z) for z in f[1:]]
        elif f[0] == "W":
            cur[2][-1].W = int(f[1])
        elif f[0] == "L":
            cur[2][-1].B.append([int(z) for z in f[1:]])
    for tid, task, brs in tasks:
        state = {"nodes": 0}; verdict = "NONE"; inc = sum(1 for b in brs if b is None)
        try:
            for b in brs:
                if b is None: continue
                y = check_and_enum(task, b, cap, state)
                if y is not None: verdict = "FOUND " + ",".join(map(str, y)); break
        except TimeoutError:
            verdict = "CUT"
        print(tid, f"q={task[0]} branches={len(brs)} incons={inc} nodes={state['nodes']} exact {verdict}", flush=True)

main()
