"""Write ../checked.tsv: row id, round, its verdict, O4's verdict, method. Reads O4's own outputs only (plus the rounds'
results files for the rows and their verdicts)."""
import os, json, csv, collections
import rows, s8_check as s8
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = os.path.join(HERE, '..')
res = rows.results(); inst = rows.instances()
cp = json.load(open(os.path.join(OUT, 'cp_kills.json')))

def orb_results(*files):
    """row -> list of (desc, verdict)"""
    d = collections.defaultdict(list)
    for f in files:
        p = os.path.join(OUT, f)
        if not os.path.exists(p): continue
        for l in open(p):
            c = l.rstrip('\n').split('\t')
            if len(c) < 5: continue
            d[c[0]].append((c[2], c[4].split()[1], c[4]))
    return d

def milp_results(*files):
    d = {}
    for f in files:
        p = os.path.join(OUT, f)
        if not os.path.exists(p): continue
        for l in open(p):
            c = l.rstrip('\n').split('\t')
            if len(c) >= 4 and (c[2] in ('set', 'BADSET') or c[0] not in d or d[c[0]][0] not in ('none', 'set', 'BADSET')): d[c[0]] = (c[2], json.loads(c[3]))
    return d

orb = orb_results('main_runs.tsv', 'main_runs2.tsv', 'extra_runs.tsv', 'extra_runs2.tsv')
mil = milp_results('milp_ta5.tsv', 'milp_struct.tsv', 'milp_struct_long.tsv', 'milp_struct_gal.tsv', 'milp_struct_rigid.tsv', 'milp_tc.tsv')
s8rows = set()
for rid, I in inst.items():
    h = s8.hyp(I['v'], I['k'], I['lam'], I['shape'])
    if h and I['k'] not in {kk for kk, _ in s8.sizes(*h)}: s8rows.add(rid)

def orb_verdict(rid):
    L = orb.get(rid, [])
    if not L: return None
    if any(v.startswith('set') for _, v, _ in L): return 'SET', '; '.join(d for d, v, _ in L if v.startswith('set'))
    best = {}
    for d, v, x in L:                      # per job (class): a none from any run decides it
        if d not in best or (v == 'none' and best[d][0] != 'none'): best[d] = (v, x)
    if all(v == 'none' for v, _ in best.values()):
        nodes = sum(int(x.split('nodes=')[1].split()[0]) for _, x in best.values())
        return 'none', 'eng/orbsearch.exe (%s), %d class(es), %d nodes in total' % (sorted(best)[0].split(' g0=')[0], len(best), nodes)
    return 'cut', 'eng/orbsearch.exe cut (%s)' % sorted(best)[0]

lists = {}
p_ = os.path.join(OUT, 'listrows.tsv')
if os.path.exists(p_):
    for l in open(p_):
        c = l.rstrip('\n').split('\t')
        if 'empty lists w=[]' not in c[3]:
            lists[c[0]] = ('none', 'exact list L(w, n) empty (ext/xeng.py): ' + c[3])
        elif ': none ' in c[4]:
            lists[c[0]] = ('none', 'code/qmilp.py on the V quotient: infeasible (' + c[4][:60] + ')')
H2_ROWS = {'N17823', 'N17825', 'N17826', 'N17828', 'N17832'}
P3_HAND = {'N1333', 'N15178', 'N15206'}
byrow = rows.by_row(res)
lines = []
def add(rid, rnd, theirs, mine, how):
    lines.append([rid, rnd, theirs, mine, how])

for rnd in ('transfer-a', 'transfer-b', 'transfer-c', 'structure'):
    for rid, (o, idea, r) in sorted(res[rnd].items(), key=lambda x: int(x[0][1:])):
        if o != 'none': continue
        tag = idea.split(' ')[0]
        theirs = 'none (%s)' % tag
        cands = []
        if rid in cp: cands.append(('none', 'code/cp.py complement positivity, own rules: ' + cp[rid]))
        if rid in s8rows: cands.append(('none', 'S8 (reviewed here, SURVIVES): code/s8_check.py own size list, k not in it'))
        if rid in lists: cands.append(lists[rid])
        if rid in H2_ROWS: cands.append(('none', 'code/h2_check2.py exhaustive inside G[2] + hand count outside G[2] (H2 SURVIVES)'))
        if rid in P3_HAND: cands.append(('none', 'hand: one zero, mu = 0 mod 4 => D symmetric, exp G = 3 => chi(D) in Z, n not a square'))
        ov = orb_verdict(rid)
        if ov: cands.append(ov)
        if rid in mil:
            v, info = mil[rid]
            how = 'code/specmilp.py (own 0/1 program, lists from 4-ant exact engine), %s binaries, %ss' % (info.get('binaries'), info.get('secs'))
            cands.append(({'none': 'none', 'set': 'SET', 'cut': 'cut'}.get(v, v), how))
        if not cands:
            chk = sorted(r2 for r2, (o2, _) in byrow.get(rid, {}).items() if o2 == 'none' and r2 in ('join', 'ant', 'search', 'search2'))
            add(rid, rnd, theirs, 'not rechecked', ('none also in checked round(s): ' + ', '.join(chk)) if chk else 'single engine (the round itself)')
            continue
        decided = [c for c in cands if c[0] in ('none', 'SET')]
        if any(c[0] == 'SET' for c in decided): mine = 'SET (DISAGREES)'
        elif decided: mine = 'none'
        else: mine = 'cut'
        add(rid, rnd, theirs, mine, ' | '.join(h for _, h in (decided or cands)))

with open(os.path.join(OUT, 'checked.tsv'), 'w', newline='', encoding='utf-8') as f:
    w = csv.writer(f, delimiter='\t', lineterminator='\n')
    w.writerow(['row', 'round', 'round verdict', 'O4 verdict', 'O4 method'])
    w.writerows(lines)
c = collections.Counter((l[1], l[3]) for l in lines)
for k in sorted(c): print(k, c[k])
