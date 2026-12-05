"""Independent check of route (B): (G1) inversion identities on the five rows' groups, and the
(G3) common-translate recipe on contractions of stored sets to G = Z_r x Z_m (r | m prime, Sylow r
of G non-cyclic, p odd with cyclic Sylow), with normalised and with raw quotient maps."""
import sys, itertools, math
from math import gcd
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[1] / 'c88-full'))
import lib
from crit import primes_of, pfactor_inv, find_t, twist_ok, lcm_list
from s1mine import divisors

def inversion_ok(inv, r):
    """Hyperplanes of the r-socle S (elementary abelian), coefficient 1; S with -(#hyperplanes through
    a nonzero point); check sum = N [x = 0] on every x of G; return N."""
    allg = list(itertools.product(*[range(d) for d in inv]))
    S = [g for g in allg if all((r * x) % d == 0 for x, d in zip(g, inv))]
    rk = round(math.log(len(S), r))
    # hyperplanes = kernels of nonzero functionals S -> Z_r; parametrise S by basis of coordinates
    basis = [j for j, d in enumerate(inv) if d % r == 0]
    coords = lambda g: tuple((g[j] // (inv[j] // r)) % r for j in basis)
    hyp = set()
    for fnl in itertools.product(range(r), repeat=rk):
        if not any(fnl): continue
        hyp.add(frozenset(g for g in S if sum(a * b for a, b in zip(fnl, coords(g))) % r == 0))
    hyp = list(hyp)
    through = sum(1 for Lh in hyp if S[1] in Lh) if len(S) > 1 else 0
    nz = [g for g in S if any(g)][0]
    through = sum(1 for Lh in hyp if nz in Lh)
    N = len(hyp) - through
    ok = all(sum(1 for Lh in hyp if g in Lh) - through * (g in S) == N * (not any(g)) for g in allg)
    return len(hyp), through, N, ok

for inv, r in [([2, 154], 2), ([2, 2, 110], 2), ([2, 198], 2), ([3, 147], 3)]:
    print('G1', inv, 'r =', r, '(#hyperplanes, coeff of S, N, identity holds):', inversion_ok(inv, r))

def glue_test(maxv=400):
    sets = lib.load_objects() + lib.load_johnson()
    res = dict(cases=0, norm_ok=0, raw_fail=0, Gfixed=0)
    for name, inv, v, k, lam, D in sets:
        n = k - lam
        for dq in itertools.product(*[divisors(d) for d in inv]):
            dq = [d for d in dq if d > 1]
            if len(dq) != 2: continue
            r, m = sorted(dq)
            if not (primes_of(r) == [r] and m % r == 0) or r * m > maxv: continue
            if tuple(sorted(dq)) != tuple(dq): continue
            for p in primes_of(m):
                if p == 2 or p == r: continue
                pp, hp = pfactor_inv([r, m], p)
                ps = pp[0]; s = round(math.log(ps, p)); h = r * m // ps
                if gcd(n, h) != 1: continue
                w = lcm_list(hp); ts = find_t(ps, w, n, p, s)
                if not ts: continue
                if s == 1 and not twist_ok(hp, n, p): continue
                t = ts[0]
                # contraction of D to Z_r x Z_m: coordinates of the stored group reduced
                F = {}
                idx = [j for j in range(len(inv))]
                for x, a in D.items():
                    pass
                # map stored group -> (Z_r x Z_m) via the coordinate-wise contraction that produced dq
                res['cases'] += 0
                yield name, inv, D, n, (r, m), p, s, ps, t

def run(maxv):
    import collections
    st = collections.Counter()
    sets = lib.load_objects() + lib.load_johnson()
    for name, inv, v, k, lam, D in sets:
        n = k - lam
        for dq in itertools.product(*[divisors(d) for d in inv]):
            nz = [j for j, d in enumerate(dq) if d > 1]
            if len(nz) != 2: continue
            r, m = dq[nz[0]], dq[nz[1]]
            if not (primes_of(r) == [r] and m % r == 0) or r * m > maxv: continue
            for p in primes_of(m):
                if p == 2 or p == r: continue
                pp, hp = pfactor_inv([r, m], p)
                ps = pp[0]; s = round(math.log(ps, p)); h = r * m // ps
                if gcd(n, h) != 1: continue
                w = lcm_list(hp); ts = find_t(ps, w, n, p, s)
                if not ts: continue
                if s == 1 and not twist_ok(hp, n, p): continue
                t = ts[0]
                F = collections.Counter()
                for x, a in D.items():
                    F[(x[nz[0]] % r, x[nz[1]] % m)] += a
                G = [(a, b) for a in range(r) for b in range(m)]
                f = lambda g: F.get(g, 0)
                alpha = (0, m // ps)
                fixedG = [g for g in G if all(f(((t * x + g[0]) % r, (t * y + g[1]) % m)) == f(((x + g[0]) % r, (y + g[1]) % m)) for x, y in G)]
                # surjective maps phi(x, y) = a*(m//r)*x + b*y mod m with order-r kernel in the socle
                kers = {}
                for a in range(r):
                    for b in range(m):
                        if gcd(gcd(a * (m // r), b), m) != 1: continue
                        ker = frozenset(g for g in G if (a * (m // r) * g[0] + b * g[1]) % m == 0)
                        if len(ker) == r: kers.setdefault(ker, []).append((a, b))
                if len(kers) != r + 1: st['bad-kers'] += 1; continue
                def maps(normalise):
                    out = []
                    for ker, ab in kers.items():
                        a, b = ab[-1] if not normalise else ab[0]
                        if normalise:
                            # rescale by a unit u of Z_m with u*b = 1 mod ps, u = 1 mod m/ps
                            u = next(u for u in range(m) if gcd(u, m) == 1 and (u * b) % ps == 1 and u % (m // ps) == 1 % (m // ps))
                            a, b = (u * a) % r, (u * b) % m
                        out.append((a, b))
                    return out
                def recipe(ms):
                    phis = [lambda g, a=a, b=b: (a * (m // r) * g[0] + b * g[1]) % m for a, b in ms]
                    Bs = []
                    for ph in phis:
                        Fi = collections.Counter()
                        for g in G: Fi[ph(g)] += f(g)
                        Bi = [c for c in range(m) if all(Fi[(t * y + c) % m] == Fi[(y + c) % m] for y in range(m))]
                        Bs.append(Bi)
                    if any(not B for B in Bs): return None
                    b1 = Bs[0][0]
                    # b in <alpha> with pi(phi_1(b)) = pi(b1)
                    cands = [(0, (j * alpha[1]) % m) for j in range(ps)]
                    b = next((c for c in cands if phis[0](c) % ps == b1 % ps), None)
                    return b is not None and all(ph(b) in B for ph, B in zip(phis, Bs)), b
                rn = recipe(maps(True)); rr = recipe(maps(False))
                st['cases'] += 1
                st['G has fixed translate'] += bool(fixedG)
                if rn is None: st['a quotient without fixed translate'] += 1; continue
                st['normalised recipe works'] += rn[0]
                st['normalised b is a fixed translate of F on G'] += rn[0] and rn[1] in fixedG
                if rr is not None: st['raw recipe fails'] += (not rr[0])
                st['p=%d s=%d' % (p, s)] += 1
    print(dict(st))

if __name__ == '__main__':
    run(int(sys.argv[1]) if len(sys.argv) > 1 else 400)
