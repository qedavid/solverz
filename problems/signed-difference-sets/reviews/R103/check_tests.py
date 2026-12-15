"""Validate the checker, recompute Tests/RdsSds.lean instances, sweep Bose's affine RDS."""
import sys
from grp import Group, is_rds, sds_params, combo, corr_direct
from bose import affine_cyclic, prime_power

# --- validation of the checker on Pott's examples and broken sets ---
G8 = Group([8])
assert is_rds(G8, {(0,), (1,), (3,)}, {(0,), (4,)}, 1)          # Pott Ex. 1.1.10(2)
assert not is_rds(G8, {(0,), (1,), (2,)}, {(0,), (4,)}, 1)
assert not is_rds(G8, {(0,), (1,), (3,)}, {(0,), (2,), (4,), (6,)}, 1)
G33 = Group([3, 3])
assert is_rds(G33, {(0, 0), (1, 1), (2, 1)}, {(0, 0), (0, 1), (0, 2)}, 1)  # Pott Ex. 1.1.10(3)
assert not is_rds(G33, {(0, 0), (1, 1), (2, 1)}, {(0, 0), (1, 0), (2, 0)}, 1)
# SDS checker: known CW(7,4)? use (7,3,1) difference set {1,2,4} as all +1 -> SDS (3, 1)
G7 = Group([7])
D = {x: (1 if x[0] in (1, 2, 4) else 0) for x in G7.elems}
assert sds_params(G7, D) == (3, 1) and sds_params(G7, D, fft=False) == (3, 1)
D[(3,)] = -1
assert sds_params(G7, D) is None and sds_params(G7, D, fft=False) is None
print("checker validated")


def predict_affine(q, n, lam):
    v = n * (q + 1)
    p = {}
    p['R-N'] = (q + n, n) if lam == n + 2 else ((v, v - 4) if n == 1 else None)
    p['G-2R-N'] = (n * q, q * (n - 4)) if n == 4 * (lam + 1) else ((v - 1, None) if n == 1 else None)
    p['G-R-2N'] = (v - q, v - 2 * q) if lam + 4 == 4 * n else ((1, 0) if n == 1 else None)
    return p


COMBOS = {'R-N': (0, 1, -1), 'G-2R-N': (1, -2, -1), 'G-R-2N': (1, -1, -2)}


def check_affine(G, R, N, q, n, lam, tag, fft=True):
    assert is_rds(G, R, N, lam) and not (set(R) & set(N)) and len(R) == q and len(N) == n
    assert G.v == n * (q + 1) and q == n * lam + 1
    pred = predict_affine(q, n, lam)
    bad = []
    got_all = {}
    for name, (a, b, c) in COMBOS.items():
        D = combo(G, R, N, a, b, c)
        got = sds_params(G, D, fft)
        got_all[name] = got
        pr = pred[name]
        if n == 1 and name == 'G-2R-N':
            ok = got is not None  # n = 1: -1 on R = G - 0, 0 at 0: (v-1, v-5) always
        else:
            ok = (got == pr)
        if not ok:
            bad.append((name, got, pr))
    return bad, got_all


def check_semi(G, R, N, n, fft=True):
    assert is_rds(G, R, N, n) and set(R) & set(N) == {G.zero()} and len(R) == n * n and G.v == n ** 3
    out = {}
    for name, (a, b, c), pr in [('R-N', (0, 1, -1), (n * n + n - 2, n - 2)),
                                ('G-R-N', (1, -1, -1), (n ** 3 - n * n - n + 2, n ** 3 - 2 * n * n - n + 2))]:
        got = sds_params(G, combo(G, R, N, a, b, c), fft)
        out[name] = (got, pr, got == pr)
    return out


if __name__ == '__main__':
    # --- the tests' sets (Tests/RdsSds.lean) ---
    for p in (2, 3, 5):
        G = Group([p, p, p])
        R = {(x, y, (x * y) % p) for x in range(p) for y in range(p)}
        N = {(0, 0, z) for z in range(p)}
        print('semiregular {(x,y,xy)} in F_%d^3:' % p, check_semi(G, R, N, p, fft=(p == 5)))
        if p == 2:
            assert not is_rds(G, R, {(0, 0, 0), (0, 1, 0)}, 2)
    for v, Rl, Nl, q, n, lam in [(20, [1, 2, 4, 9, 13, 15, 16, 17, 18], [0, 10], 9, 2, 4),
                                 (80, [1, 2, 15, 37, 49, 53, 56, 58, 64], list(range(0, 80, 10)), 9, 8, 1),
                                 (40, [1, 2, 9, 13, 15, 16, 18, 24, 37], [0, 10, 20, 30], 9, 4, 2)]:
        G = Group([v])
        R = {(r,) for r in Rl}; N = {(x,) for x in Nl}
        bad, got = check_affine(G, R, N, q, n, lam, 'test', fft=False)
        print('test affine Z%d (q=%d,n=%d,lam=%d):' % (v, q, n, lam), got, 'BAD' if bad else 'ok')
    G = Group([20])
    assert not is_rds(G, {(r,) for r in [1, 2, 4, 9, 13, 15, 16, 17, 8]}, {(0,), (10,)}, 4)
    # Lean test: R-N for the C40 set is not an SDS with lam 4 or 0 (stated in Tests) - covered above.

    # --- floor-division reading of (n/2 - 1)^2: n = 5, q = 1 ---
    G = Group([10]); R = {(1,)}; N = {(0,), (2,), (4,), (6,), (8,)}
    assert is_rds(G, R, N, 0)
    print('n=5,q=1 G-2R-N:', sds_params(G, combo(G, R, N, 1, -2, -1), fft=False))
    # --- q = 0 degenerate: R empty, N = G, any lam ---
    G = Group([3]); N = set(G.elems)
    print('q=0: IsRDS(empty, G, 7) =', is_rds(G, set(), N, 7), ' R-N:', sds_params(G, combo(G, set(), N, 0, 1, -1), fft=False))

    # --- Bose sweep ---
    qmax = int(sys.argv[1]) if len(sys.argv) > 1 else 128
    nbad = 0; ncase = 0; hits = {k: [] for k in COMBOS}
    for q in range(2, qmax + 1):
        if prime_power(q) is None:
            continue
        for n in range(1, q):
            if (q - 1) % n:
                continue
            v, Rl, Nl = affine_cyclic(q, n)
            G = Group([v])
            R = {(r,) for r in Rl}; N = {(x,) for x in Nl}
            lam = (q - 1) // n
            bad, got = check_affine(G, R, N, q, n, lam, 'bose', fft=True)
            ncase += 1
            for k in COMBOS:
                if got[k] is not None and n >= 2:
                    hits[k].append((q, n, v) + got[k])
            if bad:
                nbad += 1
                print('MISMATCH', q, n, bad)
    print('Bose cases', ncase, 'mismatches', nbad)
    for k, h in hits.items():
        print(k, 'SDS for n>=2 at (q, n, v, k, lam):', h)
