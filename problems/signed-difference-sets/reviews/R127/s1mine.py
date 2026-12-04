"""Independent check of S1 and of the Theorem A / B fixed translate on stored sets and their
coordinate-wise contractions. f is an integer function on prod Z_d; t acts by multiplication."""
import sys, itertools, math, time
from math import gcd
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1] / 'c88-full'))
import lib  # loaders only
from crit import primes_of, pfactor_inv, find_t, twist_ok, lcm_list

MAXV = int(sys.argv[1]) if len(sys.argv) > 1 else 400
ONLY_NONCYC = len(sys.argv) > 2 and sys.argv[2] == 'nc'

def divisors(d): return [e for e in range(1, d + 1) if d % e == 0]

def autocorr_ok(inv, F, n):
    """|chi(F)|^2 = n off the trivial character <=> autocorrelation n[g=0] + const."""
    pts = list(F.items()); cnt = {}
    for x, a in pts:
        for y, b in pts:
            g = tuple((u - w) % d for u, w, d in zip(x, y, inv)); cnt[g] = cnt.get(g, 0) + a * b
    z = tuple(0 for _ in inv); v = math.prod(inv)
    vals = [cnt.get(g, 0) for g in itertools.product(*[range(d) for d in inv]) if g != z]
    return len(set(vals)) <= 1 and cnt.get(z, 0) - (vals[0] if vals else 0) == n

def test(inv, F, n, p, t, s):
    v = math.prod(inv); i = [j for j, d in enumerate(inv) if d % p == 0][0]
    ps = p ** s
    alpha = tuple((inv[j] // ps if j == i else 0) for j in range(len(inv)))
    P = [tuple(k * (ps // p) * a % d for a, d in zip(alpha, inv)) for k in range(p)]
    allg = list(itertools.product(*[range(d) for d in inv]))
    H = sorted({tuple(ps * x % d for x, d in zip(g, inv)) for g in allg})
    tinv = pow(t, -1, lcm_list(inv))
    f = lambda y: F.get(y, 0)
    add = lambda x, y: tuple((a + b) % d for a, b, d in zip(x, y, inv))
    mul = lambda k, x: tuple(k * a % d for a, d in zip(x, inv))
    ft = {y: f(mul(tinv, y)) for y in allg}
    # coset reps of P
    reps, seen = [], set()
    for g in allg:
        if g in seen: continue
        reps.append(g); seen.update(add(g, q) for q in P)
    def const_on_P(g):
        return all(len({g(add(r, q)) for q in P}) == 1 for r in reps)
    s1 = []
    for eps in (1, -1):
        for a in range(ps):
            for dl in H:
                sh = add(mul(a, alpha), dl)
                neg = tuple((-x) % d for x, d in zip(sh, inv))
                if const_on_P(lambda y: ft[y] - eps * f(add(y, neg))):
                    s1.append((eps, a, dl))
    # fixed translate by a power of alpha
    fixed = []
    for c in range(ps):
        sh = mul(c, alpha)
        g = lambda y: f(add(y, sh))  # g = f translated
        if all(g(mul(t, y)) == g(y) for y in allg): fixed.append(c)
    return s1, fixed

def main():
    sets = lib.load_objects() + lib.load_johnson()
    stats = dict(cases=0, s1fail=0, Afail=0, Bfail=0, A=0, B=0, nc=0, ncA=0, ncB=0)
    seen = set(); t0 = time.time()
    for name, inv, k, lam, *_ in [(x[0], x[1], x[3], x[4], x[5]) for x in sets]:
        pass
    for name, inv, v, k, lam, D in sets:
        n = k - lam
        for dq in itertools.product(*[divisors(d) for d in inv]):
            vq = math.prod(dq)
            if vq > MAXV or vq == 1: continue
            for p in primes_of(vq):
                if p == 2: continue
                pp, hp = pfactor_inv(dq, p)
                if len(pp) != 1: continue
                h = vq // pp[0]
                if gcd(n, h) != 1: continue
                nc = lcm_list(hp) != h if hp else False
                if ONLY_NONCYC and not nc: continue
                F = {}
                for x, a in D.items():
                    y = tuple(u % e for u, e in zip(x, dq)); F[y] = F.get(y, 0) + a
                F = {x: a for x, a in F.items() if a}
                key = (tuple(sorted(dq)), tuple(sorted(F.items())), p)
                s = round(math.log(pp[0], p)); w = lcm_list(hp) if hp else 1
                ts = find_t(pp[0], w, n, p, s)
                if not ts: continue
                for t in ts[:3]:
                    sig = (name, dq, p, t)
                    s1, fixed = test(list(dq), F, n, p, t, s)
                    stats['cases'] += 1; stats['nc'] += nc
                    if not s1:
                        stats['s1fail'] += 1; print('S1 FAIL', name, dq, p, t, flush=True)
                    if s == 1 and twist_ok(hp, n, p):
                        stats['A'] += 1; stats['ncA'] += nc
                        if not fixed: stats['Afail'] += 1; print('A FAIL', name, dq, p, t, s1[:3], flush=True)
                    if s >= 2:
                        stats['B'] += 1; stats['ncB'] += nc
                        if not fixed: stats['Bfail'] += 1; print('B FAIL', name, dq, p, t, flush=True)
    print(stats, round(time.time() - t0), 's')

if __name__ == "__main__":
    main()
