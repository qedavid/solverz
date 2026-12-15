"""Recompute, per H91 row, the multiplier group on F2's quotient H with mfi.py (independent) and compare.
Usage: python run64.py out.tsv [ids...]"""
import sys, re, csv, math, time
sys.path.insert(0, __import__('os').path.dirname(__file__))
from mfi import *
ROOT = "problems/signed-difference-sets/scratch/"
WT = "problems/signed-difference-sets/instances.csv"
inst = {r['id']: r for r in csv.DictReader(open(WT, encoding='utf-8'))}
rows = [l.split('\t') for l in open(ROOT + 'handover/rows/H91.tsv', encoding='utf-8').read().splitlines()[1:]]
res = {l.split('\t')[0]: l.split('\t') for l in open(ROOT + 'ideator/2026-11-17-deeper/F2-cutsearch/results.tsv', encoding='utf-8').read().splitlines()[1:]}
want = set(sys.argv[2:])
out = open(sys.argv[1], 'a')
for p in rows:
    rid, key = p[0], p[1]
    if want and rid not in want: continue
    I = inst[rid]
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', I['key']); v, k, lam = int(m[1]), int(m[2]), int(m[3])
    f = [int(x) for x in m[4].split(',')]
    keyok = I['key'] == key and I['status'] == 'open'
    h = res[rid][5]
    fH = [int(x) for x in re.search(r'H=\[([^\]]*)\]', h)[1].split(',')]
    g = re.search(r'gens=\[([^\]]*)\]', h); gens = [int(x) for x in g[1].split(',')] if g and g[1].strip() else []
    rr = re.search(r'\tr=(\d+)', h) or re.search(r' r=(\d+)', h)
    # H must be a quotient of G: componentwise check is not enough in general; check |H| | v and exp H | exp G and H's p-parts embed
    t0 = time.time()
    M0, Mp, notes, opens, G = mf_group(v, k, lam, fH)
    claimed = closure(list(M0) + gens, G.ex)
    ok = claimed <= Mp
    r_claim = len(G.orbits(claimed)[0]); r_mine = len(G.orbits(Mp)[0])
    dead = mann_dead(k - lam, Mp, G.ex)
    out.write(f"{rid}\t{key}\tkey_status_ok={keyok}\tf={f}\tH={fH}\t|K|={v // G.N}\tM0={len(M0)}\tclaimed={len(claimed)}\tmine={len(Mp)}\tclaimed_subset_mine={ok}"
              f"\tr_claim={r_claim}\tr_F2={rr[1] if rr else '-'}\tr_mine={r_mine}\tdead={dead[:2]}\t{'; '.join(notes)}\topen={'; '.join(opens)}\t{time.time() - t0:.1f}s\n")
    out.flush()
