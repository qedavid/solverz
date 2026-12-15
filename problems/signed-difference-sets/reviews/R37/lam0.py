"""Remark: with lambda = 0 the trivial character is divisible too, so Y = 0 mod Q on Z_m (not only constant).
Strengthened kill: Q * floor(c/Q) ... i.e. kill iff floor(c/Q) == 0, or (Ma) 2*floor(c/Q) < p^b. Checked vs known CWs."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scan_cw import factor, vp, selfconj, divisors, known, OPEN14, c29

def lam0(N, s):
    for m in divisors(N):
        if m == 1: continue
        c = N // m
        Q = 1
        for q in (factor(s) if s > 1 else {}):
            if m % q and selfconj(q, m): Q *= q ** vp(s, q)
        t = c // Q
        if t == 0: return (m, 'C5', Q, c)
        for p in factor(m):
            d = m // p ** vp(m, p)
            if selfconj(p, d) and 2 * t < p ** vp(s, p): return (m, p, vp(s, p), Q, c)
    return None

cl = [(N, s) for s in range(2, 20) for N in range(s * s, 1000) if known(N, s) and lam0(N, s)]
print('clashes with known CWs:', cl[:10], len(cl))
extra = [(N, s * s) for s in range(2, 20) for N in range(s * s, 1000) if lam0(N, s) and not c29(N, s)]
print('pairs killed by the lambda=0 form but not by C29 (N<1000):', len(extra))
for N, s in OPEN14: print(f'CW({N},{s*s})', lam0(N, s))
