"""Independent scan of rule C29 (Ma's lemma x Turyn) on cyclic CW(N, s^2), against Gordon's table.

Written from scratch (no import from solver/ or reviews/). In Z_N every quotient is Z_m, m | N.
C29 on H = Z_m: p | m prime, j = v_p(m), d = m / p^j, p self-conjugate mod d (p^i = -1 mod d, i > 0),
b = v_p(s); Q = prod q^{v_q(s)} over primes q | s, q != p, q not dividing m, q self-conjugate mod m.
Kill iff 2c < p^b Q, c = N / m. Q = 1 is C21 (Ma's rule alone).
"""
import sys

def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def vp(n, p):
    e = 0
    while n % p == 0: n //= p; e += 1
    return e

def selfconj(q, m):
    """exists i > 0 with q^i = -1 (mod m); m coprime to q."""
    if m <= 2: return True
    x = q % m
    for _ in range(m):
        if x == m - 1: return True
        if x == 1: return False
        x = x * q % m
    return False

def divisors(n):
    return [d for d in range(1, n + 1) if n % d == 0]

def c29(N, s, use_q=True):
    """All (m, p, b, Q, c) on which C29 kills CW(N, s^2)."""
    hits = []
    for m in divisors(N):
        if m == 1: continue
        c = N // m
        for p in factor(m):
            d = m // p ** vp(m, p)
            if not selfconj(p, d): continue
            b = vp(s, p)
            Q = 1
            if use_q:
                for q in factor(s) if s > 1 else {}:
                    if q != p and m % q != 0 and selfconj(q, m):
                        Q *= q ** vp(s, q)
            if 2 * c < p ** b * Q:
                hits.append((m, p, b, Q, c))
    return hits

# Gordon, dmgordon.org/circulant-weighing-matrices/ (updated 2026-09-03): known proper CW(n, s^2), n < 1000.
# ('m', c): all multiples cm >= k; plain int n: that order (its multiples exist by inflation).
TABLE = {
    2: [('m', 2), 7], 3: [13, 24, 26], 4: [('m', 14), 21, 31, 62, 63], 5: [31, 33, 62, 71, 124, 142],
    6: [('m', 26), ('m', 48), 91, 168, 182], 7: [57, 87, 114, 171],
    8: [('m', 42), ('m', 62), 73, 127, 217, 254, 434, 511], 9: [91, 121, 182, 312],
    10: [('m', 62), ('m', 66), ('m', 142), 217, 231, 434, 497, 868, 994], 11: [133, 665],
    12: [('m', 182), 273, ('m', 336), 403, 546, 744, 806, 819], 13: [183, 549],
    14: [('m', 114), ('m', 174), ('m', 342), 399, 609, 798], 15: [403, 429, 744, 806, 858, 923],
    16: [('m', 146), ('m', 254), 273, 341, ('m', 434), 511, 651, 682, 819, 889], 17: [307],
    18: [('m', 182), ('m', 242), ('m', 624), 847], 19: [381],
}

def known(N, s):
    k = s * s
    if N < k: return False
    for e in TABLE[s]:
        base = e[1] if isinstance(e, tuple) else e
        if N % base == 0: return True
    return False

OPEN14 = [(112, 6), (117, 6), (180, 6), (195, 6), (156, 9), (195, 9), (198, 9),
          (112, 10), (120, 10), (155, 10), (156, 10), (165, 10), (182, 10), (195, 10)]
# AGZ Table 10 (22 open pairs, 2019); Tan 2608.18468 settles 8 of them.
AGZ22 = OPEN14 + [(105, 6), (140, 6), (116, 7), (120, 7), (192, 7), (140, 8), (180, 8), (196, 8)]

if __name__ == '__main__':
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 999
    clash, kills = [], {}
    for s in range(2, 20):
        for N in range(s * s, NMAX + 1):
            h = c29(N, s)
            if h:
                kills[(N, s)] = h
                if known(N, s): clash.append((N, s, h[0]))
    print('pairs killed by C29 (incl. C21):', len(kills), ' clashes with known CWs:', len(clash))
    for x in clash[:20]: print('  CLASH', x)
    for s in (6, 10):
        only = [N for N in range(s * s, 201) if c29(N, s) and not c29(N, s, use_q=False)]
        c21 = [N for N in range(s * s, 201) if c29(N, s, use_q=False)]
        print(f'k={s*s}, n<=200: C29-only kills {only}')
        print(f'k={s*s}, n<=200: C21 kills {c21}')
    print('AGZ Table 10 pairs hit:')
    for N, s in AGZ22:
        print(f'  CW({N},{s*s})', 'open14' if (N, s) in OPEN14 else 'Tan', c29(N, s))
