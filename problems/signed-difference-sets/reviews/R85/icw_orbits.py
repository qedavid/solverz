# Independent check of the G6 divided lists: integer Y on Z_m, |Y| <= box, sum Y^2 = N, Y Y^(-1) = N*delta,
# Y(t*x + h) = Y(x) for some h (C82 multiplier, h reduced mod gcd(t-1, m) by translation).
# Exhaustive over orbit values (no node cap); autocorrelation checked exactly with integers.
import sys, math, itertools
def orbits(m, t, h):
    seen = [False]*m; out = []
    for x in range(m):
        if seen[x]: continue
        o = []; y = x
        while not seen[y]:
            seen[y] = True; o.append(y); y = (t*y + h) % m
        out.append(o)
    return out
def autocorr_ok(Y, m, N):
    if sum(v*v for v in Y) != N: return False
    for d in range(1, m//2 + 1):
        if sum(Y[x]*Y[(x+d) % m] for x in range(m)) != 0: return False
    return True
def run(m, N, box, t):
    sols = []; leaves = 0
    for h in range(math.gcd(t-1, m)):
        orbs = orbits(m, t, h); sizes = [len(o) for o in orbs]
        # all value tuples with sum sizes*v^2 = N, |v| <= box
        def rec(i, rem, vals):
            nonlocal leaves
            if i == len(orbs):
                if rem == 0:
                    leaves += 1
                    Y = [0]*m
                    for o, v in zip(orbs, vals):
                        for x in o: Y[x] = v
                    if autocorr_ok(Y, m, N): sols.append((h, Y))
                return
            for v in range(-box, box+1):
                c = sizes[i]*v*v
                if c <= rem: rec(i+1, rem-c, vals+[v])
        rec(0, N, [])
    return sols, leaves
if __name__ == '__main__':
    for spec in sys.argv[1:]:
        m, N, box, t = map(int, spec.split(','))
        sols, leaves = run(m, N, box, t)
        maxe = sorted(set(max(abs(v) for v in Y) for h, Y in sols))
        print(f'Z_{m} N={N} box={box} t={t}: {len(sols)} solutions over {leaves} energy-feasible orbit vectors; max |entry| {maxe}')
