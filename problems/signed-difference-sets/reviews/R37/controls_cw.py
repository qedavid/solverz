"""Sensitivity controls for scan_cw.py: each weakened rule must clash with known CWs."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from scan_cw import factor, vp, selfconj, divisors, known

def rule(N, s, le=False, qmod_pfree=False, no_pconj=False, b_plus=False):
    for m in divisors(N):
        if m == 1: continue
        c = N // m
        for p in factor(m):
            d = m // p ** vp(m, p)
            if not no_pconj and not selfconj(p, d): continue
            b = vp(s, p) + (1 if b_plus else 0)
            Q = 1
            for q in (factor(s) if s > 1 else {}):
                mm = d if qmod_pfree else m
                if q != p and m % q != 0 and selfconj(q, mm): Q *= q ** vp(s, q)
            if (2 * c <= p ** b * Q) if le else (2 * c < p ** b * Q): return (m, p, b, Q, c)
    return None

for name, kw in [('2c <= p^b Q', dict(le=True)), ('q self-conj only mod p-free part', dict(qmod_pfree=True)),
                 ('no p self-conjugacy', dict(no_pconj=True)), ('b one larger', dict(b_plus=True))]:
    cl = [(N, s * s, rule(N, s, **kw)) for s in range(2, 20) for N in range(s * s, 1000)
          if known(N, s) and rule(N, s, **kw)]
    print(f'{name}: {len(cl)} clashes, e.g. {cl[:4]}')
