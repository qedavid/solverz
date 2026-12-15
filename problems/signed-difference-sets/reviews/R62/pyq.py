"""Independent check (pure Python, no code shared with towerdfs or F3) of a quotient kill: on Q (type given), fibres
g_c = (t_c + m sum_{C in S_c} eps c_d(l_C - u)) / |Q| must be integers in [-W, W]; supports S_c partition the classes.
Meet in the middle on residues mod |Q|; Ramanujan sums by direct cosine sums.  No k bound, no symmetry breaking.
python pyq.py Q m t0 tau nV W     e.g.  python pyq.py 16,2 8 8 16 3 2"""
import sys, math, itertools, cmath
from collections import defaultdict
Q = [int(x) for x in sys.argv[1].split(',')]; m, t0, tau, nV, W = map(int, sys.argv[2:7])
N = math.prod(Q); E = math.lcm(*Q)
els = list(itertools.product(*[range(q) for q in Q]))
def order(c): return math.lcm(*[q // math.gcd(q, x) for q, x in zip(Q, c)])
def lev(c, x): return sum(ci * xi * (E // q) for ci, xi, q in zip(c, x, Q)) % E
seen, cls = set(), []
for c in els:
    if not any(c) or c in seen: continue
    d = order(c)
    for j in range(1, d):
        if math.gcd(j, d) == 1: seen.add(tuple(j * a % q for a, q in zip(c, Q)))
    cls.append((c, d))
def ram(d, y): return round(sum(math.cos(2 * math.pi * j * y / d) for j in range(1, d + 1) if math.gcd(j, d) == 1))
opts = []   # per class: list of (vector over Q, present?)
for c, d in cls:
    L = [lev(c, x) // (E // d) for x in els]
    roots = [(e, u) for e in ((1,) if d % 2 == 0 else (1, -1)) for u in range(d)]
    opts.append([tuple([0] * N)] + [tuple(m * e * ram(d, l - u) for l in L) for e, u in roots])
idx = sorted(range(len(cls)), key=lambda i: -len(opts[i]))
h1, h2 = [], []
for i in idx: (h1 if math.prod(len(opts[j]) for j in h1) <= math.prod(len(opts[j]) for j in h2) else h2).append(i)
def combos(h):
    out = []
    for ch in itertools.product(*[range(len(opts[i])) for i in h]):
        v = [0] * N; mask = 0
        for i, o in zip(h, ch):
            if o:
                mask |= 1 << i; w = opts[i][o]
                for x in range(N): v[x] += w[x]
        out.append((tuple(v), mask))
    return out
C1, C2 = combos(h1), combos(h2)
def supports(t):
    byres = defaultdict(list)
    for v, mk in C2: byres[tuple((t + a) % N for a in v)].append((v, mk))
    S = set()
    for v, mk in C1:
        for v2, mk2 in byres.get(tuple((-a) % N for a in v), ()):
            if all(abs(t + a + b) <= N * W for a, b in zip(v, v2)): S.add(mk | mk2)
    return S
A, B = supports(t0), supports(tau)
full = (1 << len(cls)) - 1
def rec(rem, left):
    if left == 0: return rem == 0
    if rem == 0: return 0 in B and rec(0, left - 1)
    low = rem & -rem
    return any(S & low and not S & ~rem and rec(rem & ~S, left - 1) for S in B)
cov = next((S0 for S0 in A if rec(full & ~S0, nV - 1)), None)
print(f'Q={Q} classes={len(cls)} combos={len(C1)}x{len(C2)} supports t0={len(A)} tau={len(B)}', 'COVER' if cov is not None else 'NONE')
