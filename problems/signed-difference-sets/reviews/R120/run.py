import os, sys
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'boot.py')).read())
import sys, json, re, math, glob, itertools
import numpy as np
sys.path.insert(0, '.')
import thm
from dp import only_monomial
thm.monomial_only_brute = only_monomial  # DP version (brute force cross-checked in selftest.py)

def load_objects(root):
    out = []
    for f in sorted(glob.glob(root + '/O*.txt')):
        lines = open(f, encoding='utf-8').read().split('\n')
        head = lines[0]
        mm = re.match(r'^(C\d+(?:x C?\d+|xC\d+)*)\s*\((\d+),\s*(\d+),\s*(-?\d+)\)', head.replace('×', 'x').replace(' x ', 'x'))
        if not mm: out.append((f, None, None, 'unparsed header: ' + head)); continue
        ms = [int(x) for x in re.findall(r'C(\d+)', mm.group(1))]
        D = np.zeros(ms, dtype=np.int64)
        for ln in lines[1:]:
            p = ln.split()
            if not p: continue
            D[tuple(int(x) for x in p[:-1])] = 1 if p[-1] == '+' else -1
        out.append((f, ms, D, (int(mm.group(2)), int(mm.group(3)), int(mm.group(4)))))
    return out

def load_johnson(path):
    sets = json.load(open(path, encoding='utf-8'))['sets']; out = []
    for key, d in sets.items():
        v, k, lam, ms = re.match(r'^SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)$', key).groups()
        ms = [int(x) for x in ms.split(',')]
        D = np.zeros(ms, dtype=np.int64)
        for x in d['P']: D[tuple(x)] = 1
        for x in d['N']: D[tuple(x)] = -1
        out.append((key, ms, D, (int(v), int(k), int(lam))))
    return out

def group_gen(gens, e):
    G = {1 % e}
    frontier = list(G)
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = x * g % e
            if y not in G: G.add(y); frontier.append(y)
    return G

def test_set(S, stats, viol, name):
    e = S.e; n = S.n
    fired_M, fired_B = [], []
    gt = {}
    for t in thm.units(e):
        if t == 1: continue
        F = S.F(t)
        flat = F.ravel()
        nz = np.nonzero(flat)[0]
        is_mult = len(nz) == 1 and flat[nz[0]] == n
        if is_mult: gt[t] = tuple(int(c) for c in S.idx[nz[0]])
        M = S.Mt(t); B = S.Bt(t)
        stats['pairs'] += 1
        if np.any(flat % M): viol.append((name, t, 'step2: M_t=%d does not divide F' % M))
        if flat.min() < -S.beta: viol.append((name, t, 'step3: min F=%d < -beta=%d' % (flat.min(), -S.beta)))
        if flat.min() == -S.beta: stats['step3_tight'] += 1
        if S.k == S.v and np.any(flat % 4): viol.append((name, t, '(b): 4 does not divide F'))
        if np.any(flat % B): viol.append((name, t, 'R1/R2: B_t=%d does not divide F' % B))
        if B != M: stats['B_ne_M'] += 1
        cM = thm.clauses(S, M)
        cB = thm.clauses(S, B) if B != M else cM
        for c in cM: stats['fire_' + c] += 1
        for c in cB:
            if c not in cM: stats['fireR_' + c] += 1
        if cM: fired_M.append(t)
        if cB: fired_B.append(t)
        if (cM or cB) and not is_mult:
            viol.append((name, t, 'CONCLUSION: clauses %s/%s fire (M=%d,B=%d,beta=%d) but t is not a multiplier' % (cM, cB, M, B, S.beta)))
        if is_mult and not (cM or cB): stats['mult_not_claimed'] += 1
        if is_mult: stats['mult'] += 1
    # translate step
    for label, fired in (('A', fired_M), ('AR', fired_B)):
        if not fired: continue
        A = group_gen(fired, e)
        if any(t not in gt for t in A if t != 1):
            viol.append((name, None, 'group %s contains a non-multiplier' % label)); continue
        two = 2 ** thm.vq(e, 2)
        img = {t % two for t in A} if two > 1 else {0}
        cyc = any(len(group_gen([t], two)) == len(img) for t in img) if two > 1 else True
        centred = math.gcd(math.gcd(S.P, S.N), S.v) == 1 or cyc
        fix = A if centred else {t for t in A if t % 4 == 1}
        stats['trans_' + label] += 1
        if not centred: stats['trans_restricted_' + label] += 1
        def fixed_exists(group):
            ok = np.ones(len(S.idx), dtype=bool)
            for t in group:
                if t == 1: continue
                g = np.array(gt[t])
                lhs = (S.idx * (1 - t)) % np.array(S.ms)
                ok &= np.all(lhs == g, axis=1)
            return ok.any()
        if not fixed_exists(fix):
            viol.append((name, None, 'TRANSLATE: no translate fixed by %s (|fix|=%d, centred=%s)' % (label, len(fix), centred)))
        if not centred and not fixed_exists(A): stats['full_A_not_fixing_' + label] += 1

if __name__ == '__main__':
    from collections import Counter
    which = sys.argv[1]
    if which == 'objects': items = load_objects(sys.argv[2])
    elif which == 'johnson': items = load_johnson(sys.argv[2])
    stats = Counter(); viol = []; bad = []
    for name, ms, D, info in items:
        if ms is None: bad.append((name, info)); continue
        S = thm.SDS(ms, D)
        if not S.ok or (S.k, S.lam) != (info[1], info[2]) or S.v != info[0]: bad.append((name, 'not an SDS with the stated parameters')); continue
        if S.n <= 0: bad.append((name, 'n<=0')); continue
        stats['sets'] += 1
        test_set(S, stats, viol, str(name))
    print(dict(stats)); print('skipped', len(bad), bad[:10])
    print('violations', len(viol))
    for v_ in viol[:40]: print(v_)
