"""Independent exact check of a quotient image (H90 refuter). Shares no code with O3's tower or second_milp.py.
A valid image on an abelian group Q (box w): integer Y on Q with |Y| <= w, Y Y^(-1) = n + mu Q (mu = lam w), sum Y = s,
sum max(0,Y) <= ptot <= sum floor((w+Y)/2). Fourier DFS: one alpha in Z[zeta_d] with alpha conj(alpha) = n per cyclic
subgroup of the dual (exact Fincke-Pohst in Fractions, or the root-of-unity list when n is square and self-conjugate);
every subgroup S of the dual checked when complete (integral, box, counts). Exact integers throughout.
usage: python qimg.py --row N1234 --quot 3,9 [--time T] [--nosym] [--lemma] [--all]"""
import sys, math, time, csv, re
from fractions import Fraction
import numpy as np

def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def phi(n):
    r = n
    for p in factor(n): r = r // p * (p - 1)
    return r
def mu_(n):
    f = factor(n)
    return 0 if any(e > 1 for e in f.values()) else (-1) ** len(f)
def ram(d, m):  # Ramanujan sum c_d(m)
    m %= d; g = d if m == 0 else math.gcd(d, m)
    return mu_(d // g) * phi(d) // phi(d // g)
_cyc = {}
def cyclo(d):  # Phi_d, integer coefficients low -> high
    if d in _cyc: return _cyc[d]
    num = [-1] + [0] * (d - 1) + [1]
    for e in range(1, d):
        if d % e == 0:
            den = cyclo(e); q = [0] * (len(num) - len(den) + 1); r = num[:]
            for i in range(len(q) - 1, -1, -1):
                q[i] = r[i + len(den) - 1]
                for j in range(len(den)): r[i + j] -= q[i] * den[j]
            assert all(x == 0 for x in r[:len(den) - 1]); num = q
    _cyc[d] = num; return num
def red(p, d):  # reduce mod Phi_d
    c = cyclo(d); m = len(c) - 1; p = list(p) + [0] * max(0, m - len(p))
    for i in range(len(p) - 1, m - 1, -1):
        t = p[i]
        if t:
            for j in range(m + 1): p[i - m + j] -= t * c[j]
    return tuple(p[:m])
def pmul(a, b, d):
    r = [0] * (len(a) + len(b))
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b): r[i + j] += x * y
    return red(r, d)
def pconj(a, d):
    r = [0] * d
    for j, x in enumerate(a): r[(-j) % d] += x
    return red(r, d)
def fp_list(d, n):
    """all alpha in Z[zeta_d] (power basis) with alpha * conj(alpha) = n, exact"""
    m = phi(d)
    M = [[Fraction(ram(d, a - b)) for b in range(m)] for a in range(m)]
    D = [Fraction(0)] * m; U = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        D[i] = M[i][i] - sum(D[k] * U[k][i] ** 2 for k in range(i))
        assert D[i] > 0
        U[i][i] = Fraction(1)
        for j in range(i + 1, m):
            U[i][j] = (M[i][j] - sum(D[k] * U[k][i] * U[k][j] for k in range(i))) / D[i]
    bound = Fraction(m * n); x = [0] * m; out = []; target = tuple([n] + [0] * (m - 1))
    def rec(i, R):
        c = -sum(U[i][j] * x[j] for j in range(i + 1, m))
        rr = math.sqrt(float(R / D[i])); cf = float(c)
        for xi in range(math.floor(cf - rr) - 1, math.ceil(cf + rr) + 2):
            t = D[i] * (xi - c) ** 2
            if t > R: continue
            x[i] = xi
            if i == 0:
                a = tuple(x)
                if pmul(a, pconj(a, d), d) == target: out.append(a)
            else: rec(i - 1, R - t)
        x[i] = 0
    rec(m - 1, bound)
    return out
FPL = r'problems/signed-difference-sets/scratch/parallel/round2/H90/fpl/target/release/fpl.exe'
LISTS = r'problems/signed-difference-sets/scratch/parallel/round2/H100/lists'
FPCAP = 2000000000
def fpl_list(d, n):  # own Rust Fincke-Pohst (validated against fp_list), cached
    import os, subprocess
    f = os.path.join(LISTS, '%d_%d.txt' % (d, n))
    if not os.path.exists(f):
        out = subprocess.run([FPL, str(d), str(n), str(FPCAP)], capture_output=True, text=True).stdout
        open(f, 'w').write(out)
    L = open(f).read().splitlines()
    if not L[0].endswith('COMPLETE'): os.remove(f); raise ValueError('fpl capped d=%d n=%d' % (d, n))
    return [tuple(int(t) for t in l.split()) for l in L[1:]]
def selfconj(p, d):
    e = d
    while e % p == 0: e //= p
    if e <= 2: return True
    y = p % e; seen = set()
    while y not in seen:
        if y == e - 1: return True
        seen.add(y); y = y * p % e
    return False
def lemma_list(d, n):
    rn = math.isqrt(n); out = set()
    for j in range(d):
        z = [0] * d; z[j] = rn; out.add(red(z, d)); z[j] = -rn; out.add(red(z, d))
    return sorted(out)

class Group:
    def __init__(self, mods):
        self.mods = mods; self.q = math.prod(mods); self.L = 1
        for m in mods: self.L = self.L * m // math.gcd(self.L, m)
        self.el = []
        def gen(i, cur):
            if i == len(mods): self.el.append(tuple(cur)); return
            for a in range(mods[i]): gen(i + 1, cur + [a])
        gen(0, [])
        self.ix = {e: i for i, e in enumerate(self.el)}
        q = self.q
        self.add = np.array([[self.ix[tuple((x + y) % m for x, y, m in zip(a, b, mods))] for b in self.el] for a in self.el], dtype=np.int32)
        self.P = np.array([[sum(x * y * (self.L // m) for x, y, m in zip(a, b, mods)) % self.L for b in self.el] for a in self.el], dtype=np.int64)
    def order(self, i):
        d = 1
        for x, m in zip(self.el[i], self.mods):
            o = m // math.gcd(x, m); d = d * o // math.gcd(d, o)
        return d
    def mult(self, j, i): return self.ix[tuple(j * x % m for x, m in zip(self.el[i], self.mods))]

def subgroups(G):
    cyc = {}
    for a in range(1, G.q):
        d = G.order(a); S = frozenset(G.mult(j, a) for j in range(d))
        cyc.setdefault(S, a)
    pp = [S for S in cyc if len(factor(len(S))) == 1]
    allS = {frozenset([0])}; todo = [frozenset([0])]
    while todo:
        S = todo.pop()
        for C in pp:
            if C <= S: continue
            T = frozenset(int(G.add[s, c]) for s in S for c in C)
            if T not in allS: allS.add(T); todo.append(T)
    return cyc, sorted(allS, key=len)

def search(mods, w, n, mu, s, ptot, tlimit=600.0, sym=True, lemma=False, count_all=False, lists=None, log=print, plant=None, iv=0):
    G = Group(mods); q = G.q
    cyc, subs = subgroups(G)
    classes = sorted(cyc.items(), key=lambda t: (len(t[0]), t[1]))  # (elements, rep)
    rn = math.isqrt(n); square = rn * rn == n
    vals = {}
    for S, a in classes:
        d = len(S)
        if d not in vals:
            if lists is not None and d in lists: vals[d] = lists[d]
            elif lemma and square and all(selfconj(p, d) for p in factor(n)): vals[d] = lemma_list(d, n)
            elif phi(d) > 12 and square and all(selfconj(p, d) for p in factor(n)): vals[d] = lemma_list(d, n)
            elif phi(d) > 12: raise ValueError('no list for d=%d' % d)
            elif phi(d) >= 4: vals[d] = fpl_list(d, n)
            else: vals[d] = fp_list(d, n)
    cls = []  # per class: rep, d, pairing array, columns (nch x q), alpha list, mult-by-zeta index map
    for S, a in classes:
        d = len(S); pa = (G.P[a] * d // G.L) % d
        R = np.array([ram(d, t) for t in range(d)], dtype=np.int64)
        al = vals[d]; m = phi(d)
        basis = np.array([R[(j - pa) % d] for j in range(m)], dtype=np.int64)  # m x q
        cols = np.array(al, dtype=np.int64).reshape(len(al), m) @ basis if al else np.zeros((0, q), dtype=np.int64)
        idx = {t: i for i, t in enumerate(al)}
        zeta = tuple([0, 1] + [0] * (m - 2)) if m >= 2 else red([0, 1], d)
        zm = [idx[pmul(t, zeta, d)] for t in al]
        cls.append(dict(rep=a, d=d, pa=pa, cols=cols, n=len(al), zm=zm, el=S))
    if plant is not None:  # planted image Y: its class values must be in the lists; DFS restricted to them
        Y = np.array(plant, dtype=np.int64)
        for c in cls:
            d = c['d']; v_ = [0] * d
            for y in range(q): v_[int(c['pa'][y])] += int(Y[y])
            al = red(v_, d)
            idx = {t: i for i, t in enumerate(vals[d])}
            if al not in idx: return dict(result='LIST-MISS', d=d, alpha=al)
            c['plant'] = idx[al]
    # constraints: every nontrivial subgroup S of the dual
    cons = []
    for S in subs:
        if len(S) == 1: continue
        mem = [ci for ci, c in enumerate(cls) if c['rep'] in S]
        perp = [y for y in range(q) if all(G.P[a, y] == 0 for a in S)]
        cid = -np.ones(q, dtype=np.int64); nz = 0
        for y in range(q):
            if cid[y] < 0:
                for t in perp: cid[G.add[y, t]] = nz
                nz += 1
        assert nz == len(S)
        perm = np.argsort(cid, kind='stable')
        cons.append(dict(size=len(S), mem=set(mem), perm=perm, wp=len(perp), box=w * len(perp)))
    # order: repeatedly complete the constraint with the fewest unassigned classes (ties: smaller S)
    order, done = [], set()
    while len(order) < len(cls):
        best = min((c for c in cons if c['mem'] - done), key=lambda c: (len(c['mem'] - done), c['size']))
        for ci in sorted(best['mem'] - done, key=lambda ci: cls[ci]['d']): order.append(ci); done.add(ci)
    pos = {ci: t for t, ci in enumerate(order)}
    at = [[] for _ in order]
    for c in cons: at[max(pos[ci] for ci in c['mem'])].append(c)
    for L_ in at: L_.sort(key=lambda c: c['size'])
    # optional interval checks: per depth, the iv incomplete constraints with the narrowest remaining range
    ivs = [[] for _ in order]
    if iv:
        cmn = [int(c['cols'].min()) if c['n'] else 0 for c in cls]; cmx = [int(c['cols'].max()) if c['n'] else 0 for c in cls]
        for t in range(len(order)):
            cand = []
            for c in cons:
                R = [ci for ci in c['mem'] if pos[ci] > t]
                if R and any(pos[ci] <= t for ci in c['mem']):
                    lo = sum(cmn[ci] for ci in R); hi = sum(cmx[ci] for ci in R)
                    cand.append(((hi - lo) * c['wp'] / (2 * q * c['box']), c, lo, hi))
            cand.sort(key=lambda x: x[0])
            ivs[t] = [(c, lo, hi) for r, c, lo, hi in cand[:iv] if r < 1]
    log('Q=%s q=%d w=%d n=%d mu=%d s=%d ptot=%d classes=%d subgroups=%d lists=%s' % (mods, q, w, n, mu, s, ptot, len(cls), len(cons), {d: len(v) for d, v in vals.items()}))
    st = dict(nodes=0, sols=0, first=None, abort=False, all=[]); t0 = time.time()
    A = np.zeros(q, dtype=np.int64)
    def ok(c):
        sums = A[c['perm']].reshape(c['size'], c['wp']).sum(axis=1) + c['wp'] * s
        if np.any(sums % q): return False
        Y = sums // q; b = c['box']
        if np.any(np.abs(Y) > b): return False
        return np.maximum(Y, 0).sum() <= ptot <= ((b + Y) // 2).sum()
    def ok_iv(c, lo, hi):
        base = A[c['perm']].reshape(c['size'], c['wp']).sum(axis=1) + c['wp'] * s
        qb = q * c['box']
        return not (np.any(base + c['wp'] * hi < -qb) or np.any(base + c['wp'] * lo > qb))
    def dfs(t, trans):
        if t == len(order):
            st['sols'] += 1
            if st['first'] is None: st['first'] = ((A + s) // q).tolist()
            if count_all and len(st['all']) < 200000: st['all'].append(tuple(((A + s) // q).tolist()))
            if not count_all: st['abort'] = True
            return
        c = cls[order[t]]; d = c['d']
        g = d
        if sym:
            for y in trans: g = math.gcd(g, int(c['pa'][y]))
        dom = []
        for i in range(c['n']):
            j = i; keep = True
            if sym and g < d:
                for _ in range(d // g):
                    for _ in range(g): j = c['zm'][j]
                    if j < i: keep = False; break
            if keep: dom.append(i)
        if plant is not None: dom = [i for i in dom if i == c['plant']]
        nt = [y for y in trans if c['pa'][y] == 0] if sym else trans
        for i in dom:
            st['nodes'] += 1
            if st['nodes'] % 4096 == 0 and time.time() - t0 > tlimit: st['abort'] = True
            if st['abort']: return
            np.add(A, c['cols'][i], out=A)
            if all(ok(cn) for cn in at[t]) and all(ok_iv(*x) for x in ivs[t]): dfs(t + 1, nt)
            np.subtract(A, c['cols'][i], out=A)
            if st['abort']: return
    sys.setrecursionlimit(10000)
    dfs(0, list(range(q)))
    timeout = st['abort'] and st['sols'] == 0
    res = 'TIMEOUT' if timeout else ('IMAGE' if st['sols'] else 'NO-IMAGE')
    return dict(result=res, nodes=st['nodes'], sols=st['sols'], first=st['first'], all=st['all'], time=time.time() - t0, complete=(not st['abort']) if count_all else (not timeout))

WT = r'problems/signed-difference-sets/instances.csv'
def row(i):
    for r in csv.DictReader(open(WT, encoding='utf-8')):
        if r['id'] == i:
            v, k, l, g = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', r['key']).groups()
            return r['key'], int(v), int(k), int(l), [int(t) for t in g.split(',')]
def pparts(mods):
    out = {}
    for m in mods:
        for p, e in factor(m).items(): out.setdefault(p, []).append(p ** e)
    return {p: sorted(x, reverse=True) for p, x in out.items()}
def is_subgroup_type(qm, gm):  # Q embeds in G (equivalently is a quotient of G)
    P, Gp = pparts(qm), pparts(gm)
    return all(p in Gp and len(x) <= len(Gp[p]) and all(a <= b for a, b in zip(x, Gp[p])) for p, x in P.items())
def params(i, quot):
    key, v, k, l, g = row(i)
    q = math.prod(quot); assert v % q == 0 and is_subgroup_type(quot, g), 'not a quotient'
    w = v // q; n = k - l; s = math.isqrt(n + l * v); assert s * s == n + l * v
    return key, dict(w=w, n=n, mu=l * w, s=s, ptot=(k + s) // 2)
if __name__ == '__main__':
    a = sys.argv; opt = lambda f, dflt=None: a[a.index(f) + 1] if f in a else dflt
    quot = [int(t) for t in opt('--quot').split(',')]
    key, P = params(opt('--row'), quot)
    r = search(quot, tlimit=float(opt('--time', 600)), iv=int(opt('--iv', 0)), sym='--nosym' not in a, lemma='--lemma' in a, count_all='--all' in a, **P)
    print('RESULT', opt('--row'), key, 'Q=[%s]' % ','.join(map(str, quot)), r['result'], 'nodes=%d sols=%d time=%.1f complete=%s' % (r['nodes'], r['sols'], r['time'], r['complete']))
    if r['first']: print('IMAGE', ','.join(map(str, r['first'])))
