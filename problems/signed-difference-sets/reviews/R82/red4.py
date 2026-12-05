"""Independent Angle-2 check, p = 3 self-conjugate mod r, V = Z_r.  Delta list: integer vectors |Delta| <= 3, sum s/3,
Delta Delta^(-1) = n' + lam V, fixed by M(n') = cap_q <q> about 0.  Channels: zp.channels (centre 0), all translates.
R1: Delta = sum_L sigma(Y_L) mod 3; then complete R2 on every R1-compatible ordered 4-tuple:
f(u) = c0 + sum_L y_L(L(u)) in {0,+-1}, c0 = (Delta - sum_L sum_j y_L(j)) / 3 integral."""
import sys, math, itertools, collections
import numpy as np
from zp import *
from join4 import factor
p = 3
DIRS = [(1, 0), (0, 1), (1, 1), (1, 2)]
PTS = [(a, b) for a in range(p) for b in range(p)]
def deltas(r, n1, lam, s1, M):
    orbs = []; seen = set()
    for x in range(r):
        if x not in seen:
            o = sorted({x * u % r for u in M}); seen |= set(o); orbs.append(o)
    out = []; Q = n1 + lam
    def rec(i, X, sm, sq):
        if i == len(orbs):
            if sm == s1 and sq == Q and all(sum(X[x] * X[(x + g) % r] for x in range(r)) == lam for g in range(1, r)):
                out.append(list(X))
            return
        rest = sum(len(o) for o in orbs[i + 1:])
        for v in range(-3, 4):
            if sq + len(orbs[i]) * v * v > Q or abs(s1 - sm - len(orbs[i]) * v) > 3 * rest: continue
            for x in orbs[i]: X[x] = v
            rec(i + 1, X, sm + len(orbs[i]) * v, sq + len(orbs[i]) * v * v)
        for x in orbs[i]: X[x] = 0
    rec(0, [0] * r, 0, 0)
    return out
def run(r, v, k, lam, full=True):
    n = k - lam; n1 = n // 9; s = math.isqrt(n + lam * v); assert s * s == n + lam * v and s % 3 == 0
    assert selfconj(p, r)
    T = tgroup(p, r, factor(n1)); found, leaves, capped = channels(p, r, n1, T, 1); assert not capped
    M = {1}
    M = set(u for u in range(1, r) if math.gcd(u, r) == 1)
    for q in factor(n1): M &= powers(q % r, r)
    Ds = deltas(r, n1, lam, s // 3, M)
    plc = [[Y.get((x - c) % r, (0,) * p) for x in range(r)] for _, Y in found for c in range(r)]
    red = collections.defaultdict(list)
    for P in plc: red[tuple(sum(y) % p for y in P)].append(P)
    keys = list(red); R = np.array(keys, dtype=np.int64)
    print((v, k, lam), 'Z_%d' % r, "n'", n1, '|T|', len(T), 'channels about 0', len(found), 'placements', len(plc),
          'reductions', len(keys), '|M|', len(M), 'Deltas', len(Ds), flush=True)
    pairs = collections.defaultdict(list)
    for a in range(len(keys)):
        S2 = (R[a][None, :] + R) % p
        for b in range(len(keys)): pairs[S2[b].tobytes()].append((a, b))
    total = 0
    for D in Ds:
        tgt = np.array(D, dtype=np.int64) % p; ordered = 0; passing = 0
        for key, lst in pairs.items():
            need = ((tgt - np.frombuffer(key, dtype=np.int64)) % p).tobytes()
            for (c, d) in pairs.get(need, ()):
                for (a, b) in lst:
                    ordered += 1
                    if not full: continue
                    for combo in itertools.product(red[keys[a]], red[keys[b]], red[keys[c]], red[keys[d]]):
                        good = True
                        for x in range(r):
                            ys = [combo[L][x] for L in range(4)]
                            c0, rem = divmod(D[x] - sum(sum(y) for y in ys), p)
                            if rem: good = False; break
                            for (u1, u2) in PTS:
                                f = c0 + sum(ys[L][(DIRS[L][0] * u1 + DIRS[L][1] * u2) % p] for L in range(4))
                                if abs(f) > 1: good = False; break
                            if not good: break
                        passing += good
        total += passing
        print('  Delta', sorted(collections.Counter(D).items()), 'R1 ordered reduction 4-tuples', ordered, 'passing R2', passing if full else '-', flush=True)
    print('  total passing', total, flush=True)
if __name__ == '__main__':
    full = '--r1only' not in sys.argv
    for a in sys.argv[1:]:
        if a.startswith('--'): continue
        r, v, k, lam = map(int, a.split(',')); run(r, v, k, lam, full)
