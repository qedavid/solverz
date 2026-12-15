"""Positive controls: every known or constructed SDS with square n >= 4 and gcd(v, n) = 1 must pass F3 and F4, and
its own M-fixed translate must realise the data.  Uses indep.py and, separately, the ideator's rule_F3/rule_F4."""
import sys, os, math, re, itertools, random
from indep import *
WT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
sys.path.insert(0, WT + "/scratch/ideator/l2")
from feat import feats
from rule_f3 import rule_F3
from rule_f4p import rule_F4

def read_obj(path):
    lines = open(path).read().split('\n')
    hdr = lines[0]; g = hdr.split()[0]
    fac = [int(t) for t in re.findall(r'C(\d+)', g)]
    v, k, lam = map(int, re.search(r'\((\d+),(\d+),(-?\d+)\)', hdr).groups())
    D = {}
    for l in lines[1:]:
        if not l.strip(): continue
        *xs, sg = l.split(); D[tuple(int(a) for a in xs)] = 1 if sg == '+' else -1
    return fac, v, k, lam, D

def is_sds(G, D, k, lam):
    if len(D) != k: return False
    for g in G.el:
        if not any(g): continue
        if sum(D[x] * D.get(G.add(x, g), 0) for x in D) != lam: return False
    return True

def fixed_translate(G, D, s, M):
    """translate D' (x) = D(x + a), a = alpha * sum D(x) x with alpha*s = 1 mod e (as in the Lean proof)."""
    e = G.e; alpha = pow(s % e, -1, e) if e > 1 else 0
    tot = [0] * len(G.fac)
    for x, sg in D.items():
        tot = [(a + sg * b) for a, b in zip(tot, x)]
    a = tuple(alpha * t % f for t, f in zip(tot, G.fac))
    Dp = {}
    for x in G.el:
        y = G.add(x, a)
        if y in D: Dp[x] = D[y]
    inv = all(Dp.get(G.mul(x, t), 0) == Dp.get(x, 0) for x in G.el for t in M)
    return Dp, inv

def control(name, fac, v, k, lam, D, log):
    G = Grp(fac); n, m, s = row_params(v, k, lam)
    if n < 4 or m * m != n or math.gcd(v, n) != 1: return 'out-of-domain'
    assert s is not None
    assert is_sds(G, D, k, lam), name
    if sum(D.values()) < 0: D = {x: -y for x, y in D.items()}
    M = mult_M(m, G.e); orbs = G.orbits(M)
    Dp, inv = fixed_translate(G, D, s, M)
    msgs = []
    if not inv: msgs.append('TRANSLATE-NOT-M-FIXED')
    scd = [d for d in sc_divisors(G, m) if G.qorder(d) >= 2]
    nF4 = 0
    for d in scd:
        pi = G.quo(d); W = G.qorder(d); Y = {}
        for x, y in Dp.items(): Y[pi(x)] = Y.get(pi(x), 0) + y
        hs = sorted({pi(x) for x in G.el}); vals = [Y.get(h, 0) for h in hs]
        # rigid form b + eps m [h0], h0 fixed by M
        okr = False
        for h0 in hs:
            rest = [Y.get(h, 0) for h in hs if h != h0]
            if len(set(rest)) == 1 and abs(Y.get(h0, 0) - rest[0]) == m:
                fixed = all(tuple(a * t % math.gcd(f, d) for a, f in zip(h0, fac)) == h0 for t in M)
                okr = okr or fixed
        if not okr: msgs.append('NOT-RIGID d=%d %s' % (d, vals[:12]))
        if not check_F3(G, M, k, m, s, d, orbs): msgs.append('F3-KILLS-KNOWN d=%d' % d)
        e = G.e
        for d2 in range(1, e + 1):
            if e % d2 or d2 % d or d2 == d: continue
            p = d2 // d
            if len(primes_of(p)) != 1 or primes_of(p)[0] != p: continue
            if G.qorder(d2) == W: continue
            pi2 = G.quo(d2); Y2 = {}
            for x, y in Dp.items(): Y2[pi2(x)] = Y2.get(pi2(x), 0) + y
            c2 = v // G.qorder(d2)
            if sum(y * y for y in Y2.values()) != m * m + lam * c2: msgs.append('C3-SQ-FAIL d2=%d' % d2)
            r = check_F4(G, M, k, lam, m, s, d, d2, orbs)
            nF4 += 1
            if r is False: msgs.append('F4-KILLS-KNOWN d=%d d2=%d' % (d, d2))
            if r is None: msgs.append('F4-capped d=%d d2=%d' % (d, d2))
    # the ideator's own code on the row
    r = dict(m=m, v=v, fac=fac, k=k, lam=lam, s=s)
    f = feats(r)
    i3 = rule_F3(r, f); i4 = rule_F4(r, f)
    if i3: msgs.append('IDEATOR-F3-KILLS %s' % (i3,))
    if i4 and i4[0] != 'skip': msgs.append('IDEATOR-F4-KILLS %s' % (i4,))
    out = '%s (%d,%d,%d) %s m=%d s=%d |M|=%d sc=%s F4pairs=%d %s' % (name, v, k, lam, fac, m, s, len(M), scd, nF4,
                                                                    'PASS' if not msgs else ' '.join(msgs))
    print(out, flush=True); log.write(out + '\n'); log.flush()
    return msgs

if __name__ == '__main__':
    objs = sys.argv[1:]
    log = open('controls_objects.out', 'a')
    for o in objs:
        fac, v, k, lam, D = read_obj(WT + '/objects/%s.txt' % o)
        control(o, fac, v, k, lam, D, log)
