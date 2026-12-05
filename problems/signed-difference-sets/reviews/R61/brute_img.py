"""Brute force for tiny Q: all integer Y with |Y| <= w, sum Y = s, sum Y^2 = n + mu, autocorrelation mu, count check;
count up to translation. No Fourier, no code from qimg.py except nothing (standalone)."""
import sys, itertools, math
def images(mods, w, n, mu, s, ptot):
    q = math.prod(mods); el = list(itertools.product(*[range(m) for m in mods])); ix = {e: i for i, e in enumerate(el)}
    add = [[ix[tuple((x + y) % m for x, y, m in zip(a, b, mods))] for b in el] for a in el]
    sols = set(); Y = [0] * q; N2 = n + mu
    def rec(i, sm, sq):
        if sq > N2: return
        rem = q - i
        if abs(s - sm) > w * rem: return
        if i == q:
            if sm != s or sq != N2: return
            for g in range(1, q):
                if sum(Y[x] * Y[add[x][g]] for x in range(q)) != mu: return
            if not (sum(max(0, y) for y in Y) <= ptot <= sum((w + y) // 2 for y in Y)): return
            sols.add(min(tuple(Y[add[x][g]] for x in range(q)) for g in range(q)))
            return
        for y in range(-w, w + 1):
            Y[i] = y; rec(i + 1, sm + y, sq + y * y)
        Y[i] = 0
    rec(0, 0, 0)
    return sols
if __name__ == '__main__':
    mods = [int(t) for t in sys.argv[1].split(',')]; w, n, mu, s, ptot = map(int, sys.argv[2:7])
    print(len(images(mods, w, n, mu, s, ptot)))
