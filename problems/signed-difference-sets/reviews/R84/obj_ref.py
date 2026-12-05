"""On every stored object and quotient Z_p x Z_r (r not dividing n, L > 1): C77's shape, Angle 1's box and
orbit law, and the dichotomy D, for each t in Tan's group (literal hq); negative control with t outside it."""
import glob, re, math, itertools, collections
from common_ref import primes, tan_units, selfconj
st = collections.Counter(); bad = []; ex = {}
def homs(ds, q):
    idx = [i for i, d in enumerate(ds) if d % q == 0]
    for coef in itertools.product(range(q), repeat=len(idx)):
        nz = [c for c in coef if c]
        if nz and nz[0] == 1: yield dict(zip(idx, coef))
for path in glob.glob("../../../objects/O*.txt"):
    L0 = open(path).read().split("\n")
    m = re.match(r"\s*([C\dx]+)\s+\((\d+),\s*(\d+),\s*(-?\d+)\)", L0[0])
    if not m: st["unparsed"] += 1; continue
    ds = [int(a) for a in re.findall(r"\d+", m[1])]; v, k, lam = int(m[2]), int(m[3]), int(m[4]); n = k - lam
    D = {}
    for ln in L0[1:]:
        f = ln.split()
        if len(f) == len(ds) + 1 and f[-1] in "+-": D[tuple(map(int, f[:-1]))] = 1 if f[-1] == "+" else -1
    if len(D) != k or math.prod(ds) != v or n <= 0: st["skip"] += 1; continue
    name = re.search(r"O\d+", path)[0]
    for p in primes(math.gcd(v, n)):
        for r in primes(v):
            if r == p or n % r == 0: continue
            ts = sorted({T % r for T in tan_units(p, r, n)} - {1})
            if not ts: continue
            c = v // (p * r); e = 0; nn = n
            while nn % p == 0: nn //= p; e += 1
            q = p if (p > 2 and selfconj(p, r) and e >= 2) else 1; B = 2 * c // q
            outside = [t for t in range(2, r) if t not in ts]
            HP = list(itertools.islice(homs(ds, p), 40)); HR = list(itertools.islice(homs(ds, r), 40))
            for hp, hr in itertools.islice(itertools.product(HP, HR), 300):
                F = [[0] * r for _ in range(p)]
                for x, sg in D.items():
                    F[sum(a * x[i] for i, a in hp.items()) % p][sum(a * x[i] for i, a in hr.items()) % r] += sg
                FV = [sum(F[j][w] for j in range(p)) for w in range(r)]
                st["cases"] += 1
                def shift(t):
                    return [g for g in range(r) if all(len({F[j][t * w % r] - F[j][(w - g) % r] for j in range(p)}) == 1 for w in range(r))]
                for t in ts:
                    gs = shift(t)
                    if not gs: bad.append((name, p, r, t, "C77 shape")); continue
                    if p > 2:  # Angle 1: box and orbit law of the normalised lines
                        y = [[F[j][w] - F[0][w] for j in range(p)] for w in range(r)]
                        if any(a % q for yw in y for a in yw): bad.append((name, p, r, "Ma step")); continue
                        y = [[a // q for a in yw] for yw in y]
                        if any(max(yw) - min(yw) > B or max(map(abs, yw)) > B for yw in y): bad.append((name, p, r, "box"))
                        g = gs[0]
                        if any(y[t * (u + g) % r] != y[u] for u in range(r)): bad.append((name, p, r, "orbit law"))
                        st["boxcases c=%d q=%d" % (c, q)] += 1
                fixed = any(all(F[j][(t * w + a) % r] == F[j][(w + a) % r] for t in ts for j in range(p) for w in range(r)) for a in range(r))
                const = len({a % p for a in FV}) == 1
                st[("I" if fixed else "") + ("II" if const else "")] += 1
                if not fixed and not const: bad.append((name, ds, p, r, "D fails"))
                if const and not fixed and e < 2: bad.append((name, ds, p, r, "II with p||n"))
                for t in outside:
                    st["outside t: shape %s" % bool(shift(t))] += 1
print(st); print("bad:", len(bad), bad[:15])
