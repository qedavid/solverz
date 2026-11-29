"""Cross-constant (and flat) subgroups N of every order for the SDS O507, O509 on Z2^6 x Z6 = F2^7 x Z3.
Criterion: D cross-constant over N iff on each nontrivial coset psi0 + N^perp of the dual, eta -> W(psi0+eta)/W(psi0)
is a character of N^perp; flat iff W on N^perp minus 0 is d*eta(x0) for some x0. Validated against scan2 (index <= 16)."""
import sys, os, itertools, cmath, collections
w3 = [cmath.exp(2j * cmath.pi * t / 3) for t in range(3)]
def load(p):
    f = open(p); h = f.readline().split(); vkl = tuple(map(int, h[1].strip('()').split(','))); D = []
    for line in f:
        t = line.split()
        if t:
            c = list(map(int, t[:-1])); z = c[6]; bits = sum(b << i for i, b in enumerate(c[:6] + [z % 2]))
            D.append((bits, z % 3, 1 if t[-1] == '+' else -1))
    return vkl, D
pc = [bin(i).count('1') & 1 for i in range(128)]
def spaces(n, d):
    for piv in itertools.combinations(range(n), d):
        free = [[c for c in range(n) if c > p and c not in piv] for p in piv]
        for bits in itertools.product(*[itertools.product((0, 1), repeat=len(f)) for f in free]):
            rows = []
            for p, f, b in zip(piv, free, bits):
                r = 1 << p
                for c, x in zip(f, b):
                    if x: r |= 1 << c
                rows.append(r)
            yield rows
def span(rows):
    S = [0]
    for r in rows: S = S + [x ^ r for x in S]
    return S
close = lambda a, b: abs(a - b) < 1e-6
for name in sys.argv[1:]:
    (v, k, lam), D = load(os.path.join('objects', name + '.txt'))
    W = {(a, j): sum(c * (1 - 2 * pc[a & x]) * w3[(j * y) % 3] for x, y, c in D) for a in range(128) for j in range(3)}
    assert all(abs(abs(W[q]) ** 2 - (k - lam)) < 1e-6 for q in W if q != (0, 0))
    res = collections.Counter()
    for dimN2 in range(0, 8):
        for n3 in (1, 3):
            order = 2 ** dimN2 * n3
            if order in (1, v): continue
            cc = fl = 0
            for Ub in spaces(7, 7 - dimN2):          # U = N2^perp
                U = span(Ub); J = [0, 1, 2] if n3 == 1 else [0]   # N3^perp
                Np = [(u, j) for u in U for j in J]
                gens = [(b, 0) for b in Ub] + ([(0, 1)] if n3 == 1 else [])
                add = lambda p, q: (p[0] ^ q[0], (p[1] + q[1]) % 3)
                seen = set(Np); ok = True
                for a in range(128):
                    for j in range(3):
                        if (a, j) in seen: continue
                        coset = [add((a, j), e) for e in Np]; seen.update(coset)
                        f = {e: W[add((a, j), e)] / W[(a, j)] for e in Np}
                        if not all(close(f[add(e, g)], f[e] * f[g]) for e in Np for g in gens): ok = False; break
                    if not ok: break
                if not ok: continue
                cc += 1
                nz = [e for e in Np if e != (0, 0)]
                for x0b in range(128):
                    for x0y in range(3):
                        vals = [W[e] * (1 - 2 * pc[e[0] & x0b]) * w3[(-e[1] * x0y) % 3] for e in nz]
                        if all(close(t, vals[0]) for t in vals): fl += 1; break
                    else: continue
                    break
            if cc: res[(order, v // order)] = (cc, fl)
            print(name, '|N| =', order, 'index', v // order, 'cross-constant', cc, 'flat', fl, flush=True)
