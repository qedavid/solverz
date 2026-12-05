"""Build verified CWs and test C29's two intermediate congruences on every cyclic quotient.

Objects: CW(q^2+q+1, q^2) for odd primes q from the Singer relative difference set
{i : Tr(a^i) = 1} in Z_{q^3-1} folded to Z_{2v} = Z_v x Z_2 (signs from Z_2); CW(7,4), CW(2m,4) by search;
CW(4,4); CRT products of coprime orders; inflations to multiples. Every object is re-verified.
"""
import sys, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scan_cw import factor, vp, selfconj, divisors, c29

def is_cw(w):
    n = len(w)
    return all(sum(w[x] * w[(x + g) % n] for x in range(n)) == (sum(a * a for a in w) if g == 0 else 0)
               for g in range(n)) and all(a in (-1, 0, 1) for a in w)

def gf_cube_singer(q):
    # find monic irreducible cubic x^3 + a x^2 + b x + c over F_q whose root is primitive in F_{q^3}
    def mul(u, v, poly):
        r = [0] * 5
        for i in range(3):
            for j in range(3): r[i + j] = (r[i + j] + u[i] * v[j]) % q
        for k in (4, 3):  # reduce by x^3 = -(a x^2 + b x + c)
            t = r[k]; r[k] = 0
            for i in range(3): r[k - 3 + i] = (r[k - 3 + i] - t * poly[i]) % q
        return r[:3]
    order = q ** 3 - 1
    for a, b, c in itertools.product(range(q), repeat=3):
        poly = (c, b, a)  # coefficients of 1, x, x^2
        if c == 0: continue
        x, pw, ok = [0, 1, 0], [1, 0, 0], True
        seen = []
        for i in range(order):
            seen.append(pw); pw = mul(pw, x, poly)
            if pw == [1, 0, 0] and i + 1 < order: ok = False; break
        if ok and pw == [1, 0, 0]:
            # trace of x^i: Tr(z) = z + z^q + z^{q^2}; via power table
            def tr(i):
                s = [0, 0, 0]
                for e in (i, i * q, i * q * q):
                    t = seen[e % order]; s = [(s[j] + t[j]) % q for j in range(3)]
                return s
            return [i for i in range(order) if tr(i) == [1, 0, 0]], order
    raise ValueError

def cw_singer(q):
    R, order = gf_cube_singer(q); v = q * q + q + 1
    w = [0] * v
    for i in R: w[i % v] += -1 if i % 2 else 1
    return w

def search(n, k):
    for S in itertools.combinations(range(1, n), k - 1):
        S = (0,) + S
        for sg in itertools.product((1, -1), repeat=k - 1):
            w = [0] * n
            for x, e in zip(S, (1,) + sg): w[x] = e
            if is_cw(w): return w

def product(w1, w2):
    n1, n2 = len(w1), len(w2); n = n1 * n2
    return [w1[x % n1] * w2[x % n2] for x in range(n)]

def inflate(w, m):
    n = len(w); u = [0] * (n * m)
    for x in range(n): u[x * m] = w[x]
    return u

def check(w):
    """Test C29's steps on every quotient Z_m; return (#quotients, #with q, fails, kills)."""
    N = len(w); s = int(round(sum(a * a for a in w) ** 0.5))
    nq = nqq = fails = 0
    for m in divisors(N):
        if m == 1: continue
        Y = [sum(w[x] for x in range(h, N, m)) for h in range(m)]
        for p in factor(m):
            d = m // p ** vp(m, p)
            if not selfconj(p, d): continue
            b = vp(s, p); u = m // p; nq += 1
            if any((Y[(h + u) % m] - Y[h]) % p ** b for h in range(m)): fails += 1
            qs = [q for q in (factor(s) if s > 1 else {}) if q != p and m % q and selfconj(q, m)]
            for q in qs:
                nqq += 1
                if any((Y[h] - Y[0]) % q ** vp(s, q) for h in range(m)): fails += 1
    return nq, nqq, fails, c29(N, s)

if __name__ == '__main__':
    base = {}
    for q in (3, 5, 7, 11):
        w = cw_singer(q); assert is_cw(w) and sum(a * a for a in w) == q * q, q; base[f'S{q}'] = w
    base['CW7_4'] = search(7, 4); base['CW4_4'] = [1, 1, 1, -1]
    for n in (6, 10): base[f'CW{n}_4'] = search(n, 4)
    objs = dict(base)
    names = list(base)
    for a, b in itertools.combinations(names, 2):
        w1, w2 = base[a], base[b]
        from math import gcd
        if gcd(len(w1), len(w2)) == 1 and len(w1) * len(w2) <= 1000:
            objs[a + 'x' + b] = product(w1, w2)
    for nm in list(objs):
        for m in (2, 3, 5):
            if len(objs[nm]) * m <= 1000: objs[nm + f'^{m}'] = inflate(objs[nm], m)
    tot = [0, 0, 0]; bad = []
    for nm, w in objs.items():
        assert is_cw(w), nm
        nq, nqq, f, k = check(w)
        tot[0] += nq; tot[1] += nqq; tot[2] += f
        if f or k: bad.append((nm, len(w), f, k))
        print(nm, len(w), sum(a * a for a in w), 'quotients', nq, 'q-tests', nqq, 'fails', f, 'kill', k)
    print('objects', len(objs), 'quotients', tot[0], 'q-tests', tot[1], 'fails', tot[2], 'bad', bad)
