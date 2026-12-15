# Independent check of the quotient form R4 on cyclic G = Z_v: H = Z_d, coset sums Y in [-c, c].
# Usage: python quot.py id d   (prints, for every cyclic <t> <= M_H, counts with and without the weight condition)
import sys, os, math, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from grp import load_rows, multiplier_group, mult_order, powers

def run(rid, d):
    r = load_rows()[rid]; v, k, lam, n, s = r['v'], r['k'], r['lam'], r['n'], r['s']
    assert len(r['grp']) == 1 and v % d == 0
    c = v // d
    MH = multiplier_group(n, d)
    MG = multiplier_group(n, v)
    img = sorted({t % d for t in MG})
    print(rid, (v, k, lam), 'n', n, 'H = Z_%d' % d, 'c', c, '|M_H|', len(MH), 'image of M_G equal:', img == MH)
    seen = set()
    for t in MH:
        if t == 1: continue
        key = frozenset(powers(t, d))
        if key in seen: continue
        seen.add(key)
        F = [h for h in range(d) if (t * h - h) % d == 0]
        m = 0
        for h in range(d):
            if h not in F: m = math.gcd(m, mult_order(t, d // math.gcd(h, d)))
        if m <= 1 or len(F) <= 1: continue
        orbs = []
        left = set(F)
        while left:
            h = min(left); o = sorted({u * h % d for u in MH}); orbs.append(o); left -= set(o)
        R = len(orbs)
        if (2 * c + 1) ** R > 3 * 10 ** 6: print('  t', t, '|F|', len(F), 'm', m, 'R', R, 'too big'); continue
        nw = nwo = 0
        for vals in itertools.product(range(-c, c + 1), repeat=R):
            Y = {}
            for o, y in zip(orbs, vals):
                for h in o: Y[h] = y
            sm = sum(Y.values())
            if (sm - s) % m and (sm + s) % m: continue
            if (sum(y * y for y in Y.values()) - (n + lam * c)) % m: continue
            if any((sum(Y[h] * Y[(h + g) % d] for h in F) - lam * c) % m for g in F if g != 0): continue
            nwo += 1
            # weight: w(h) in [|Y|, c], w = Y mod 2, constant on orbits (M-invariance), sum over F = k mod m
            reach = {0}
            for o, y in zip(orbs, vals):
                ws = [w for w in range(abs(y), c + 1) if (w - y) % 2 == 0]
                reach = {(x + len(o) * w) % m for x in reach for w in ws}
            if k % m in reach: nw += 1
        print('  t', t, 'ord', len(key), '|F|', len(F), 'm', m, 'R', R, 'solutions without weight', nwo, 'with weight', nw)

if __name__ == '__main__':
    run(sys.argv[1], int(sys.argv[2]))
