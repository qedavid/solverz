# Controls on every stored object (cyclic and non-cyclic): verify it is an SDS, find the M-fixed
# translate (sum D(x) x = 0), check R1 for every cyclic <t> <= M, and write enumr input (positive control).
import sys, os, glob, math, re, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from grp import *

def parse(fn):
    L = open(fn, encoding='utf-8').read().split('\n')
    mm = re.match(r'^\s*((?:C\d+)(?:\s*x\s*C\d+)*)\s*\((\d+),\s*(\d+),\s*(-?\d+)\)', L[0])
    if not mm: return None
    grp = [int(x) for x in re.findall(r'C(\d+)', mm.group(1))]
    v, k, lam = int(mm.group(2)), int(mm.group(3)), int(mm.group(4))
    D = {}
    for ln in L[1:]:
        t = ln.split()
        if len(t) < 2: continue
        x = tuple(int(a) % m for a, m in zip(t[:-1], grp))
        assert len(t) - 1 == len(grp) and x not in D, fn
        D[x] = {'+': 1, '-': -1}[t[-1]]
    return grp, v, k, lam, D

def is_sds(grp, k, lam, D):
    if len(D) != k: return False
    for g in elements(grp):
        if all(a == 0 for a in g): continue
        c = sum(sg * D.get(add(x, g, grp), 0) for x, sg in D.items())
        if c != lam: return False
    return True

if __name__ == '__main__':
    cnt = collections.Counter(); enum_in = open(sys.argv[1], 'w') if len(sys.argv) > 1 else None
    for fn in sorted(glob.glob('objects/O*.txt'), key=lambda f: int(re.findall(r'\d+', os.path.basename(f))[0])):
        o = parse(fn)
        if o is None: cnt['unparsed'] += 1; print('UNPARSED', fn); continue
        grp, v, k, lam, D = o
        assert math.prod(grp) == v, fn
        n = k - lam; cnt['parsed'] += 1
        if not is_sds(grp, k, lam, D): cnt['NOT AN SDS'] += 1; print('NOT SDS', fn); continue
        if n <= 1 or math.gcd(v, n) != 1: cnt['gcd(v,n)>1 or n<=1'] += 1; continue
        e = lcm_list(grp); s = sum(D.values())
        assert s * s == n + lam * v
        W = [sum(sg * x[i] for x, sg in D.items()) % grp[i] for i in range(len(grp))]
        si = pow(s % e, -1, e)
        a = tuple(w * si % m for w, m in zip(W, grp))       # s*a = W, so D(. + a) has weighted sum 0
        E = {}
        for x, sg in D.items():
            E[tuple((xi - ai) % m for xi, ai, m in zip(x, a, grp))] = sg
        M, probs = restriction_problems(grp, n)
        if not all(E.get(act(t, x, grp), 0) == sg for t in M for x, sg in E.items()):
            cnt['NOT M-FIXED (C9 fails?)'] += 1; print('NOT FIXED', fn); continue
        if len(M) == 1: cnt['M trivial'] += 1; continue
        ntest = 0
        for p in probs:
            F, m = p['F'], p['m']
            if m <= 1 or len(F) <= 1: continue
            ntest += 1
            av = [E.get(x, 0) for x in F]
            wt = sum(x * x for x in av); sm = sum(av)
            ok = (wt - k) % m == 0 and (sm - s) % m == 0 and wt <= k
            for tb in p['tables']:
                c = sum(av[i] * av[tb[i]] for i in range(len(F)))
                ok &= (c - lam) % m == 0 and abs(lam - c) <= k - wt
            # orbit constancy on F
            ok &= all(av[i] == av[j] for i in range(len(F)) for j in range(len(F)) if p['orb'][i] == p['orb'][j])
            cnt['R1 ok' if ok else 'R1 VIOLATED'] += 1
            if not ok: print('R1 VIOLATED', fn, p['t'], len(F), m)
            cnt[('m', m)] += 1
            if enum_in and p['R'] <= 17:
                enum_in.write(f"P {os.path.basename(fn)} {p['t']} {len(F)} {m} {k} {lam} {s} {p['R']}\n")
                enum_in.write(' '.join(map(str, p['orb'])) + '\n' + f"{len(p['tables'])}\n")
                for tb in p['tables']: enum_in.write(' '.join(map(str, tb)) + '\n')
        cnt['objects with a nontrivial test' if ntest else 'no nontrivial (F,m)'] += 1
        print(fn, grp, (v, k, lam), 'M', len(M), 'tests', ntest, flush=True)
    for x in sorted(cnt.items(), key=str): print(x)
