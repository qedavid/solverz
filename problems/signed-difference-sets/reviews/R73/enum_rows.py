"""Ground truth on small rows: enumerate every M-invariant {0,+-1} function on G with weight k and sign sum +s, test the
SDS identity; compare with F3/F4 verdicts (indep.py and the ideator's code).  By C9 a row has an SDS iff it has an
M-invariant one with sign sum +s, so a complete enumeration decides the row."""
import sys, csv, re, math, time
from indep import *
WT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
sys.path.insert(0, WT + "/scratch/ideator/l2")
from feat import feats
from rule_f3 import rule_F3
from rule_f4p import rule_F4

def enum_sds(G, M, orbs, k, lam, s, node_cap):
    orbs = sorted(orbs, key=len, reverse=True)
    sizes = [len(o) for o in orbs]
    suf = [0] * (len(orbs) + 1)
    for i in range(len(orbs) - 1, -1, -1): suf[i] = suf[i + 1] + sizes[i]
    el = G.el; idx = {x: i for i, x in enumerate(el)}; v = len(el)
    addt = [[idx[G.add(x, g)] for x in el] for g in el]
    oidx = [[idx[x] for x in o] for o in orbs]
    vec = [0] * v; found = []; nodes = [0]
    shifts = [j for j in range(v) if any(el[j])]
    def rec(i, w, sm):
        nodes[0] += 1
        if nodes[0] > node_cap: raise TimeoutError
        if w == k:
            if sm != s: return
            for j in shifts:
                a = addt[j]
                if sum(vec[x] * vec[a[x]] for x in range(v) if vec[x]) != lam: return
            found.append(list(vec)); raise StopIteration
        if i == len(orbs) or w + suf[i] < k: return
        rem = suf[i + 1]
        for dv in (0, 1, -1):
            nw = w + (sizes[i] if dv else 0)
            if nw > k: continue
            ns = sm + dv * sizes[i]
            if abs(s - ns) > k - nw: continue
            for x in oidx[i]: vec[x] = dv
            rec(i + 1, nw, ns)
            for x in oidx[i]: vec[x] = 0
    try:
        rec(0, 0, 0)
    except StopIteration:
        return True, nodes[0]
    except TimeoutError:
        return None, nodes[0]
    return False, nodes[0]

if __name__ == '__main__':
    vmax = int(sys.argv[1]); cap = int(sys.argv[2]); maxorb = int(sys.argv[3])
    vmin = int(sys.argv[4]) if len(sys.argv) > 4 else 0
    out = open('enum_v%d_%d.out' % (vmin, vmax), 'w')
    for x in csv.DictReader(open(WT + '/instances.csv', encoding='utf-8')):
        v, k, lam, fac = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', x['key']).groups()
        v, k, lam = int(v), int(k), int(lam); fac = [int(t) for t in fac.split(',')]
        if v > vmax or v < vmin: continue
        n, m, s = row_params(v, k, lam)
        if n < 4 or m * m != n or math.gcd(v, n) != 1 or s is None: continue
        G = Grp(fac); M = mult_M(m, G.e)
        scd = [d for d in sc_divisors(G, m) if G.qorder(d) >= 2]
        if not scd: continue
        orbs = G.orbits(M)
        if len(orbs) > maxorb: continue
        my3 = all(check_F3(G, M, k, m, s, d, orbs) for d in scd)
        my4 = True
        for d in scd:
            for d2 in range(1, G.e + 1):
                if G.e % d2 or d2 % d or d2 == d or G.qorder(d2) == G.qorder(d): continue
                p = d2 // d
                if primes_of(p) != [p]: continue
                r4 = check_F4(G, M, k, lam, m, s, d, d2, orbs)
                if r4 is False: my4 = False
        r = dict(m=m, v=v, fac=fac, k=k, lam=lam, s=s); f = feats(r)
        i3 = rule_F3(r, f); i4 = rule_F4(r, f)
        t0 = time.time()
        ex, nodes = enum_sds(G, M, orbs, k, lam, s, cap)
        flag = ''
        if ex and (not my3 or not my4 or i3 or (i4 and i4[0] != 'skip')): flag = 'REFUTED'
        line = '%s %s status=%s orbs=%d enum=%s nodes=%d myF3=%s myF4=%s ideaF3=%s ideaF4=%s %s' % (
            x['id'], x['key'], x['status'], len(orbs), ex, nodes, 'pass' if my3 else 'KILL', 'pass' if my4 else 'KILL',
            i3, i4, flag)
        print(line, flush=True); out.write(line + '\n'); out.flush()
