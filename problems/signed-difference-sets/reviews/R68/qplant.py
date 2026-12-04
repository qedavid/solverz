"""Quotient plant control: for a known set and a chain prefix, the canonical image of the set on every level reached
must be among sct's nodes (plain mode, keep=True).  usage: qplant.py Oxx.txt|Nxxx steps(j.p,...) tlimit [flags]"""
import sys, math, re, json, numpy as np, sct, plant
name, steps, tl = sys.argv[1], sys.argv[2], float(sys.argv[3]); flags = sys.argv[4] if len(sys.argv) > 4 else ''
chain = [tuple(int(t) for t in s.split('.')) for s in steps.split(',')]
for nm, fs, v, k, lam, D in plant.objects():
    if nm == name: g = plant.inv_factors(fs); assert g == list(fs); Dv = D.reshape(-1); break
if Dv.sum() < 0: Dv = -Dv
rn = math.isqrt(k - lam)
cut = ''
try:
    sols, st, levels = sct.run(g, k, lam, lambda w: sct.rigid_list(w, rn), chain=chain, tlimit=tl, log=None, keep=True,
                               mult='m' in flags, counts='c' in flags)
except RuntimeError as ex:
    levels = ex.levels; cut = 'CUT ' + repr(ex)
out = []
for e, nodes in levels:
    P = sct.points(e); T = np.array([sct.index_of(P + P[t][None, :], e) for t in range(len(P))])
    if 'm' in flags:
        T = np.concatenate([T[:, sct.index_of(P * u, e)] for u in range(1, sct.Group(g).E) if math.gcd(u, sct.Group(g).E) == 1])
    out.append(('x'.join(map(str, e)), len(nodes), sct.canon(plant.project(Dv, g, e), T) in nodes))
print(name, g, (v, k, lam), flags, out, 'ALL-PRESENT' if all(o[2] for o in out) else 'MISSING', cut)
