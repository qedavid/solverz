# Refuter's independent orbit-fibre engine (F1/F2). Written without importing the ideator's code.
import itertools, math, collections, sys

def primes_of(n):
    out = []; p = 2
    while p * p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0: n //= p
        p += 1
    if n > 1: out.append(n)
    return out

def lcm_list(xs):
    e = 1
    for x in xs: e = e * x // math.gcd(e, x)
    return e

def mult_group(n, e):
    # u mod e with gcd(u, e) = 1 and u = p^f mod e for every prime p | n
    pw = []
    for p in primes_of(n):
        st = set(); x = 1 % e
        for _ in range(e + 1):
            st.add(x); x = x * p % e
        pw.append(st)
    if e == 1: return [1]
    return [u for u in range(1, e) if math.gcd(u, e) == 1 and all(u in st for st in pw)]

class Group:
    def __init__(self, grp):
        self.grp = tuple(grp)
        self.elts = list(itertools.product(*[range(m) for m in grp]))
        self.zero = tuple(0 for _ in grp)
        self.v = len(self.elts)
        self.e = lcm_list(grp)
    def add(self, a, b): return tuple((x + y) % m for x, y, m in zip(a, b, self.grp))
    def smul(self, u, a): return tuple((u * x) % m for x, m in zip(a, self.grp))
    def closure(self, gens):
        S = {self.zero}; frontier = [self.zero]
        while frontier:
            nf = []
            for x in frontier:
                for g in gens:
                    y = self.add(x, g)
                    if y not in S: S.add(y); nf.append(y)
            frontier = nf
        return frozenset(S)

class Level:
    # Quotient G/K: coset labels, M-classes, F1 value sets (value -> set of weights) per class.
    def __init__(self, G, K, M):
        self.K = K; self.c = len(K)
        lab = {}; reps = []
        for x in G.elts:
            if x in lab: continue
            for y in K: lab[G.add(x, y)] = len(reps)
            reps.append(x)
        self.lab = lab; self.reps = reps; self.nH = len(reps)
        assert self.nH * self.c == G.v
        self.act = {u: [lab[G.smul(u, r)] for r in reps] for u in M}
        cl = [-1] * self.nH; classes = []
        for h in range(self.nH):
            if cl[h] >= 0: continue
            orb = sorted({self.act[u][h] for u in M})
            for x in orb: cl[x] = len(classes)
            classes.append(orb)
        self.cl = cl; self.classes = classes
        fib = collections.defaultdict(list)
        for x in G.elts: fib[lab[x]].append(x)
        self.vals = []; self.orbsizes = []
        for orb in classes:
            h = orb[0]
            Mh = [u for u in M if self.act[u][h] == h]
            left = set(fib[h]); sizes = []
            while left:
                x = min(left)
                o = {G.smul(u, x) for u in M}   # MUTATION: full M-orbit size instead of the M_h-orbit
                left -= o & left; sizes.append(len(o))
            dp = {0: {0}}
            for l in sizes:
                nd = collections.defaultdict(set)
                for a, ws in dp.items():
                    for w in ws:
                        nd[a].add(w); nd[a + l].add(w + l); nd[a - l].add(w + l)
                dp = dict(nd)
            self.vals.append(dp); self.orbsizes.append(sorted(sizes))
        self.addtab = [[lab[G.add(reps[a], reps[b])] for b in range(self.nH)] for a in range(self.nH)]

def weight_ok(L, Y, k):
    reach = {0}
    for j, orb in enumerate(L.classes):
        ws = L.vals[j].get(Y[orb[0]])
        if not ws: return False
        l = len(orb)
        reach = {r + l * w for r in reach for w in ws if r + l * w <= k}
        if not reach: return False
    return k in reach

def values_ok(L, Y):
    return all(Y[orb[0]] in L.vals[j] for j, orb in enumerate(L.classes))

class CapHit(Exception): pass

def lift(L, Lp, parent_of, Yp, n, lam, budget, plain=False):
    # All M-invariant Y on L with fibre sums Yp, F1 values (box if plain), squares n + lam*c, exact correlations.
    Q = n + lam * L.c
    by_pc = collections.defaultdict(list)
    for j, orb in enumerate(L.classes):
        by_pc[Lp.cl[parent_of[orb[0]]]].append(j)
    per = []
    for pc in sorted(by_pc):
        P = Lp.classes[pc][0]
        target = Yp[P]
        kids = by_pc[pc]
        mult = [sum(1 for h in L.classes[j] if parent_of[h] == P) for j in kids]
        opts = [list(range(-L.c, L.c + 1)) if plain else sorted(L.vals[j].keys()) for j in kids]
        maxabs = [max(abs(a) for a in o) for o in opts]
        sq_w = [len(L.classes[j]) for j in kids]
        rest = [sum(m * a for m, a in zip(mult[i + 1:], maxabs[i + 1:])) for i in range(len(kids))]
        # Cauchy-Schwarz: sum sq_w*y^2 over kids i+1.. >= r^2 / csd[i] when sum mult*y = r
        csd = [sum(m * m / w for m, w in zip(mult[i + 1:], sq_w[i + 1:])) for i in range(len(kids))]
        sols = []; cur = [0] * len(kids)
        def rec(i, rem, sq):
            budget[0] -= 1
            if budget[0] < 0: raise CapHit
            if i == len(kids):
                if rem == 0: sols.append((sq, tuple(cur)))
                return
            for y in opts[i]:
                r2 = rem - mult[i] * y
                if abs(r2) > rest[i]: continue
                s2 = sq + sq_w[i] * y * y
                if s2 > Q: continue
                if csd[i] > 0 and s2 + r2 * r2 / csd[i] > Q + 1e-9: continue
                cur[i] = y
                rec(i + 1, r2, s2)
        rec(0, target, 0)
        if not sols: return []
        per.append((kids, sols))
    per.sort(key=lambda t: len(t[1]))
    minsq = [min(s for s, _ in sols) for _, sols in per]
    suffix = [0] * (len(per) + 1)
    for i in range(len(per) - 1, -1, -1): suffix[i] = suffix[i + 1] + minsq[i]
    out = []; Y = [0] * L.nH
    def comb(i, sq):
        budget[0] -= 1
        if budget[0] < 0: raise CapHit
        if i == len(per):
            if sq != Q: return
            for g in range(1, L.nH):
                row = L.addtab[g]
                if sum(Y[x] * Y[row[x]] for x in range(L.nH)) != lam * L.c: return
            out.append(list(Y)); return
        kids, sols = per[i]
        for s, vec in sols:
            if sq + s + suffix[i + 1] > Q: continue
            for j, y in zip(kids, vec):
                for h in L.classes[j]: Y[h] = y
            comb(i + 1, sq + s)
    comb(0, 0)
    return out

def join(G, A, B):
    return frozenset(G.add(a, b) for a in A for b in B)

def subgroups_over(G, K):
    # All subgroups K2 of G with K <= K2.
    cyc = set()
    for x in G.elts:
        if x in K: continue
        cyc.add(join(G, K, G.closure([x])))
    subs = set(cyc) | {K}
    frontier = list(cyc)
    while frontier:
        nf = []
        for A in frontier:
            for B in cyc:
                if B <= A: continue
                C = join(G, A, B)
                if C not in subs: subs.add(C); nf.append(C)
        frontier = nf
    return subs

def is_prime(x):
    return x > 1 and all(x % p for p in range(2, int(x ** 0.5) + 1))

def images(G, M, K, n, lam, s, k, cap=2_000_000, solcap=50000, allsubs=None, plain=False, filter_all=True):
    # Returns (survivors on G/K or None when capped, info).
    if allsubs is None: allsubs = subgroups_over(G, K)
    chain = [frozenset(G.elts)]
    while chain[-1] != K:
        A = chain[-1]
        cands = [B for B in allsubs if K <= B < A and is_prime(len(A) // len(B))]
        cands.sort(key=lambda B: (-len(B), sorted(B)))
        chain.append(cands[0])
    levels = [Level(G, B, M) for B in chain]
    budget = [cap]; cur = [[s]]; trace = []
    try:
        for i in range(1, len(levels)):
            L = levels[i]; Lp = levels[i - 1]
            parent_of = [Lp.lab[r] for r in L.reps]
            nxt = []
            for Yp in cur:
                nxt += lift(L, Lp, parent_of, Yp, n, lam, budget, plain)
                if len(nxt) > solcap: raise CapHit
            if not plain: nxt = [Y for Y in nxt if weight_ok(L, Y, k)]
            trace.append((L.nH, len(nxt)))
            cur = nxt
            if not cur: break
    except CapHit:
        return None, dict(trace=trace, nodes=cap - budget[0])
    info = dict(trace=trace, nodes=cap - budget[0])
    if not cur or plain or not filter_all: return cur, info
    Lk = levels[-1]; cs = set(chain)
    extra = [Level(G, B, M) for B in allsubs if B not in cs]
    surv = []
    for Y in cur:
        ok = True
        for L2 in extra:
            Y2 = [0] * L2.nH
            for h in range(Lk.nH): Y2[L2.lab[Lk.reps[h]]] += Y[h]
            if not values_ok(L2, Y2) or not weight_ok(L2, Y2, k): ok = False; break
        if ok: surv.append(Y)
    info.update(before_filter=len(cur), extra_levels=len(extra))
    return surv, info

def row_setup(grp, v, k, lam):
    n = k - lam
    G = Group(grp); assert G.v == v
    assert math.gcd(v, n) == 1
    s2 = n + lam * v; s = math.isqrt(s2); assert s * s == s2
    return G, mult_group(n, G.e), n, s
