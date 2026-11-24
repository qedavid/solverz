"""S2 control with lambda != 0 and no box on X_0: for two integer weighing vectors W, W' (WW* = W'W'* = n, any
integer entries) with the same odd support S != 0, X_0 = W' + a*V (a even, a != 0, -2r'/w) and W form an integer pair
with X_0X_0* = n + mu*V, mu = a(2r' + a w) != 0, X_0 = W mod 2. S2 then says: on every Sylow part P with all primes
of n sc, a multiplier t != 1 (mod p) and L cap P = 0, the spike points of W' and W on P agree.
Enumeration: all M_V-fixed W (DFS on orbit values with sum of squares n, exact autocorrelation), all translates
(complete by C9). usage: python wpairs.py R m1 m2 ..."""
import sys, itertools, math
from math import gcd
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from rows import factor, sc, powers, lcm

R = int(sys.argv[1]); mods = [int(x) for x in sys.argv[2:]]
n = R * R
V = list(itertools.product(*[range(m) for m in mods])); w = len(V)
idx = {x: i for i, x in enumerate(V)}
expV = 1
for m in mods: expV = lcm(expV, m)
assert gcd(n, w) == 1
M = None
for q in factor(n): M = powers(q, expV) if M is None else M & powers(q, expV)
M = sorted(M)
mul = lambda t, x: tuple(t * a % m for a, m in zip(x, mods))
add = lambda x, y: tuple((a + b) % m for a, b, m in zip(x, y, mods))
seen = set(); orbits = []
for x in V:
    if x in seen: continue
    o = sorted({mul(t, x) for t in M}); seen |= set(o); orbits.append(o)
orbits.sort(key=len)
sizes = [len(o) for o in orbits]
sols = []
def dfs(i, rem, cur):
    if rem == 0:
        sols.append(cur + [0] * (len(orbits) - i)); return
    if i == len(orbits): return
    c = 0
    while sizes[i] * c * c <= rem:
        for val in ({c, -c} if c else {0}):
            dfs(i + 1, rem - sizes[i] * c * c, cur + [val])
        c += 1
dfs(0, n, [])
def vec(t):
    Y = [0] * w
    for i, o in enumerate(orbits):
        for x in o: Y[idx[x]] = t[i]
    return Y
def ok(Y):
    return all(sum(Y[idx[x]] * Y[idx[add(x, y)]] for x in V) == 0 for y in V[1:])
Ws = [vec(t) for t in sols]
Ws = [Y for Y in Ws if ok(Y)]
print(f'V={mods} n={n} |M|={len(M)} orbits={len(orbits)} candidates={len(sols)} fixed weighing vectors={len(Ws)}', flush=True)
allW = {}
for Y in Ws:
    for z in V:
        Wz = tuple(Y[idx[add(x, z)]] for x in V)
        allW[Wz] = 1
allW = list(allW)
byS = {}
for W in allW:
    S = frozenset(x for x in V if W[idx[x]] % 2)
    if S: byS.setdefault(S, []).append(W)
print('all weighing vectors (with translates):', len(allW), 'odd ones:', sum(len(v) for v in byS.values()),
      'distinct odd supports:', len(byS), flush=True)
parts = []
for p in factor(w):
    pe = [p ** factor(m).get(p, 0) for m in mods]
    if all(sc(qq, max(pe)) for qq in factor(n)) and any(t % p != 1 for t in M):
        parts.append((p, pe))
print('usable Sylow parts:', [p for p, _ in parts])
def spike(F, pe):
    C = {}
    for x in V:
        key = tuple(a % b for a, b in zip(x, pe)); C[key] = C.get(key, 0) + F[idx[x]]
    nz = [key for key in C if C[key] != 0]
    assert len(nz) == 1 and abs(C[nz[0]]) == R, C
    return nz[0]
checked = viol = nontriv = periodic_diff = 0
for S, lst in byS.items():
    L = [g for g in V if all(add(x, g) in S for x in S)]
    for p, pe in parts:
        LP0 = not any(any(a % b for a, b in zip(g, pe)) for g in L)
        pts = {spike(W, pe) for W in lst}
        cls = {tuple(abs(c) for c in W) for W in lst}
        if len(lst) > 1:
            nontriv += sum(1 for A in lst for B in lst if A != B and tuple(-c for c in A) != B)
        if LP0:
            checked += 1
            if len(pts) > 1: viol += 1; print('S2 VIOLATION', p, S, pts)
        elif len(pts) > 1: periodic_diff += 1
print(f'odd supports x parts checked (L cap P = 0): {checked}; ordered pairs W != +-W\' with equal S: {nontriv}; '
      f'violations: {viol}; supports with L cap P != 0 and two spike points: {periodic_diff}')
