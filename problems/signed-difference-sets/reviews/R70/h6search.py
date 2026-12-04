"""Independent exhaustive search (own code, exact integers; shares nothing with x_ma_c5.rs,
madividedresrows.py or I25's engine). Enumerates EVERY integer vector Z on H' = prod Z_f (no
translation/negation normalisation) with |Z| <= c, sum Z = +s' or -s', sum Z^2 = Q,
sum_y Z(y) Z(y+g) = t for every g != 0, sum |Z| <= amax, and (if M > 1) all Z(y) congruent mod M.
Prune: partial sums (Cauchy-Schwarz on the rest) and, per shift g, the completed part of
sum_y (Z(y) - Z(y+g))^2 = 2(Q - t) can only grow. Every leaf is rechecked against the plain
autocorrelation. Returns (number of vectors, nodes, first few vectors)."""
import itertools, math, sys

def elements(fs):
    return list(itertools.product(*[range(f) for f in fs]))

def search(fs, c, Q, t, s1, amax, M=1, cap=10**9, keep=5):
    els = elements(fs)
    N = len(els)
    idx = {e: i for i, e in enumerate(els)}
    add = [[idx[tuple((a + b) % f for a, b, f in zip(x, y, fs))] for y in els] for x in els]
    shifts = list(range(1, N))  # index 0 is the identity (all zeros)
    assert els[0] == tuple(0 for _ in fs)
    D = 2 * (Q - t)
    if D < 0:
        return 0, 0, []
    # pairs (y, y+g) completed when both indices assigned: when assigning position i, the pairs
    # with max(y, y+g) == i are completed.
    comp = [[] for _ in range(N)]  # comp[i] = list of (g, j) with j < i, pair (i, j) for shift g
    for g in shifts:
        for y in range(N):
            z = add[y][g]
            if z == y:
                continue
            i, j = max(y, z), min(y, z)
            comp[i].append((g, j))
    targets = [s1, -s1] if s1 != 0 else [0]
    Z = [0] * N
    dsum = [0] * N
    found = []
    count = 0
    nodes = 0
    def feasible(pos, sm, sq, ab):
        R = N - pos
        if sq > Q or ab > amax:
            return False
        if R == 0:
            return sq == Q and sm in targets
        for T in targets:
            d = T - sm
            if abs(d) <= R * c and d * d <= R * (Q - sq):
                return True
        return False
    def rec(pos, sm, sq, ab, res):
        nonlocal count, nodes
        nodes += 1
        if nodes > cap:
            raise RuntimeError("cap")
        if pos == N:
            if sq == Q and sm in targets and ab <= amax:
                for g in shifts:
                    assert dsum[g] <= D
                corr_ok = all(sum(Z[y] * Z[add[y][g]] for y in range(N)) == t for g in shifts)
                d_ok = all(dsum[g] == D for g in shifts)
                assert corr_ok == d_ok, (Z, corr_ok, d_ok)
                if corr_ok:
                    count += 1
                    if len(found) < keep:
                        found.append(list(Z))
            return
        for x in range(-c, c + 1):
            if M > 1 and pos > 0 and (x - res) % M != 0:
                continue
            nsq = sq + x * x
            if nsq > Q:
                continue
            Z[pos] = x
            ok = True
            touched = []
            for g, j in comp[pos]:
                dd = (x - Z[j]) ** 2
                dsum[g] += dd
                touched.append((g, dd))
                if dsum[g] > D:
                    ok = False
            if ok and feasible(pos + 1, sm + x, nsq, ab + abs(x)):
                rec(pos + 1, sm + x, nsq, ab + abs(x), x if pos == 0 else res)
            for g, dd in touched:
                dsum[g] -= dd
        Z[pos] = 0
    rec(0, 0, 0, 0, 0)
    return count, nodes, found

if __name__ == "__main__":
    pass
