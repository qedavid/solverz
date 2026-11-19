"""Own check of F2's control_fixed data: every coset-sum solution listed in cf.tsv/cf2.tsv (found with C10's group M0)
is decoded with my own orbits, verified exactly (D_H D_H^(-1) = n + lam|K| H, |coef| <= |K|), normalised, and must be
fixed by every t of MY group M+_H (mfi.mf_group).  Usage: python control_cf2.py out.tsv cf.tsv cf2.tsv"""
import sys, os, re, csv, math, itertools
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mfi import mf_group
WT = "problems/signed-difference-sets/instances.csv"
inst = {r['id']: r for r in csv.DictReader(open(WT, encoding='utf-8'))}
F2 = "problems/signed-difference-sets/scratch/ideator/2026-11-17-deeper/F2-cutsearch/"
out = open(sys.argv[1], 'w'); st = dict(tasks=0, sols=0, badeq=0, larger=0, notfixed=0, normroute=0)
cache = {}
for fn in sys.argv[2:]:
    for l in open(F2 + fn):
        p = l.rstrip('\n').split('\t')
        if len(p) < 9 or p[1] != 'FOUND' or not p[8]: continue
        rid, hs = p[0].split('|'); fH = [int(x) for x in hs.split(',')]
        m = re.match(r'SDS\((\d+),(\d+),(-?\d+),', inst[rid]['key']); v, k, lam = int(m[1]), int(m[2]), int(m[3]); n = k - lam
        if (rid, hs) not in cache: cache[(rid, hs)] = mf_group(v, k, lam, fH, cap=200_000)
        M0, Mp, notes, opens, G = cache[(rid, hs)]
        K = v // G.N; st['tasks'] += 1
        if len(Mp) == len(M0): continue
        st['larger'] += 1; st['normroute'] += any('norm' in x for x in notes)
        orbs, _ = G.orbits(M0)
        for sv in p[8].split(';'):
            b = [int(x) for x in sv.split()]
            if len(b) != len(orbs): st['badeq'] += 1; continue
            a = np.zeros(G.N, dtype=np.int64)
            for bi, o in zip(b, orbs): a[o] = bi
            T = {i: int(c) for i, c in enumerate(a) if c}
            ac = G.autocorr(T)
            if not (ac[0] == n + lam * K and (ac[1:] == lam * K).all() and abs(a).max() <= K): st['badeq'] += 1; continue
            st['sols'] += 1
            s = int(a.sum()); sig = (G.co * a[:, None]).sum(0)
            g = np.array([(-int(sig[j]) * pow(s % G.f[j], -1, G.f[j])) % G.f[j] for j in range(len(G.f))])
            A = G.add(); gi = int(np.ravel_multi_index(tuple(g), G.f))
            an = np.zeros_like(a); an[A[:, gi]] = a                      # translate by g
            bad = [t for t in Mp if not (an[G.perm(t)] == an).all()]
            if bad: st['notfixed'] += 1; out.write(f"NOTFIXED\t{rid}\t{hs}\t{bad[:4]}\t{sv[:80]}\n"); out.flush()
        out.write(f"{rid}|{hs}\t|M0|={len(M0)}\t|M+|={len(Mp)}\t{'; '.join(notes)}\n"); out.flush()
out.write(f"#STATS {st}\n"); print(st)
