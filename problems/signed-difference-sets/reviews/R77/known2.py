"""Controls on the known cyclic SDSs with a prime p | n, p || v (Sylow-p = Z_p), all with p^2 | n:
 (a) S's step 2 (needs only p | n): for psi != 1 of V into char p, psi-bar(Y) != 0 => psi(D_j) = 0 for all slices j;
 (b) step 1 (exclusive: not both psi(Y), psi-bar(Y) zero), which needs p^2 not dividing n: expected to FAIL somewhere;
 (c) S itself (needs p || n): expected to fail somewhere (negative control of the checker);
 (d) R's group (t = 1 mod p, t in <p> mod |V|, t in <q> mod v for q | n/p^e): multiplier or not."""
import sys, random, math
from rows import ROOT, fac

def gf(p, f):
    """GF(p^f) by an irreducible monic m of degree f (Rabin test); elements are length-f coefficient lists."""
    def polymod(r, m):
        r = list(r)
        while len(r) >= len(m):
            c = r[-1]
            if c:
                sh = len(r) - len(m)
                for i, y in enumerate(m): r[sh + i] = (r[sh + i] - c * y) % p
            r.pop()
        return (r + [0] * (len(m) - 1))[:len(m) - 1]
    def mulmod(a, b, m):
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b): r[i + j] = (r[i + j] + x * y) % p
        return polymod(r, m)
    def powmod(a, e, m):
        res = polymod([1], m)
        while e:
            if e & 1: res = mulmod(res, a, m)
            a = mulmod(a, a, m); e >>= 1
        return res
    def pgcd(a, b):
        a = [x % p for x in a]; b = [x % p for x in b]
        while any(b):
            while b and b[-1] == 0: b.pop()
            while a and a[-1] == 0: a.pop()
            if len(a) < len(b): a, b = b, a; continue
            inv = pow(b[-1], -1, p); c = a[-1] * inv % p; sh = len(a) - len(b)
            for i, y in enumerate(b): a[sh + i] = (a[sh + i] - c * y) % p
            while a and a[-1] == 0: a.pop()
            a, b = b, a
        while a and a[-1] == 0: a.pop()
        return a
    rng = random.Random(1)
    while True:
        m = [rng.randrange(p) for _ in range(f)] + [1]
        x = polymod([0, 1], m)
        if powmod(x, p ** f, m) != x: continue
        ok = True
        for r in fac(f):
            h = powmod(x, p ** (f // r), m); d = [(a - b) % p for a, b in zip(h, x)]
            if len(pgcd(list(m), d)) > 1: ok = False
        if ok: return m, mulmod, powmod, polymod

def analyse(obj, p):
    lines = open(f'{ROOT}/objects/{obj}.txt').read().split('\n')
    v, k, lam = map(int, lines[0].split('(')[1].rstrip(')').split(','))
    D = [0] * v
    for l in lines[1:]:
        if l.strip():
            x, s = l.split(); D[int(x)] = 1 if s == '+' else -1
    n = k - lam; m = v // p
    sl = [[D[next(x for x in range(v) if x % p == j and x % m == y)] for y in range(m)] for j in range(p)]
    Y = [sum(sl[j][y] for j in range(p)) for y in range(m)]
    f = 1
    while pow(p, f, m) != 1: f += 1
    mod, mulmod, powmod, polymod = gf(p, f)
    # primitive m-th root of unity in GF(p^f)
    q = p ** f; rng = random.Random(2)
    one = polymod([1], mod)
    while True:
        g = [rng.randrange(p) for _ in range(f)]
        if not any(g): continue
        z = powmod(g, (q - 1) // m, mod)
        if powmod(z, m, mod) == one and all(powmod(z, m // r, mod) != one for r in fac(m)): break
    pw = [polymod([1], mod)]
    for _ in range(m - 1): pw.append(mulmod(pw[-1], z, mod))
    def ev(vec, i):   # psi_i(vec) = sum vec[y] zeta^(i y)
        acc = [0] * f
        for y, c in enumerate(vec):
            if c:
                w = pw[i * y % m]
                acc = [(a + c * b) % p for a, b in zip(acc, (w + [0] * f)[:f])]
        return any(acc)
    step2_bad = excl_bad = 0
    for i in range(1, m):
        yv, ybar = ev(Y, i), ev(Y, (-i) % m)
        if ybar and any(ev(sl[j], i) for j in range(p)): step2_bad += 1
        if not yv and not ybar: excl_bad += 1
    u = pow(m, -1, p); z = [sum(r) for r in sl]
    S_bad = sum(1 for a in range(p) for b in range(p) for g in range(m)
                if (sum(sl[a][(y + g) % m] * sl[b][y] for y in range(m)) - u * z[a] * z[b]) % p)
    # R's group
    pp = {pow(p, e, m) for e in range(f)}
    T = [t for t in range(2, v) if math.gcd(t, v) == 1 and t % p == 1 and t % m in pp
         and all(any(pow(qq, e, v) == t for e in range(v)) for qq in fac(n) if qq != p)]
    def is_mult(t):
        Dt = [0] * v
        for x in range(v): Dt[t * x % v] = D[x]
        return any(all(Dt[x] == D[(x - h) % v] for x in range(v)) for h in range(v))
    mult = {t: is_mult(t) for t in T}
    print(obj, (v, k, lam), 'n', n, fac(n), 'p', p, '|V|', m, 'f', f, '| step2 violations', step2_bad,
          '| both psi(Y), psibar(Y) zero for', excl_bad, 'characters | S violations', S_bad, 'of', p * p * m,
          '| R-group', mult, flush=True)

for obj, p in [('O214', 5), ('O447', 3), ('O505', 3), ('O513', 7), ('O61', 2), ('O236', 2)]:
    analyse(obj, p)
