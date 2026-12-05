"""Brief 5: merge my runs with the search round's results into checked.tsv and print the summary.
Usage: python compare.py <my tsv files...>"""
import sys, os, csv, re, collections
SRC = r"F:/WIN_DATA/Documents/Coding/solverz/problems/signed-difference-sets/scratch/ideator/2026-11-15-search"
HERE = os.path.dirname(os.path.abspath(__file__))

def kv(s): return dict(x.split('=', 1) for x in s.split() if '=' in x)

theirs = {}
for r in csv.DictReader(open(SRC + '/results.tsv', encoding='utf-8'), delimiter='\t'):
    if r['outcome'] == 'none': theirs[r['id']] = r
# their box points per row (pass files), only where the row closed with one lattice
their_box = {}
for fn in os.listdir(SRC):
    if not fn.endswith('.tsv') or fn in ('results.tsv', 'undecided.tsv', 'sets.tsv', 'quot_tasks.tsv'): continue
    for l in open(os.path.join(SRC, fn), encoding='utf-8', errors='replace'):
        t = l.rstrip('\n').split('\t')
        if len(t) > 4 and t[1] == 'NONE' and 'prefixes=' in t[4]:
            d = kv(t[4])
            their_box.setdefault(t[0], set()).add((int(d['prefixes']), int(d['boxpts'])))

RANK = {'NONE': 5, 'FOUND': 5, 'DEAD': 4, 'CUT': 2, 'TIMEOUT': 1, 'SKIP': 1, 'ERROR': 0, 'NORESULT': 0, 'GENERROR': 0}
mine = {}
for fn in sys.argv[1:]:
    if not os.path.exists(fn): continue
    for l in open(fn, encoding='utf-8'):
        t = l.rstrip('\n').split('\t')
        if len(t) < 5: continue
        rec = dict(id=t[0], mode=t[1], label=t[2], par=t[3], st=t[4], info=t[5] if len(t) > 5 else '', src=os.path.basename(fn))
        old = mine.get(t[0])
        if old is None or RANK.get(rec['st'], 0) > RANK.get(old['st'], 0): mine[t[0]] = rec

rows = []; summ = collections.Counter(); strata = collections.defaultdict(collections.Counter); single = []
for rid, r in theirs.items():
    h = r['how tested']
    mode = 'd' if 'I1d' in r['idea'] else 'c' if 'I1c' in r['idea'] else 'ab'
    rr = int(re.search(r'r=(\d+)', h)[1])
    eng = 'v1' if 'engine v1' in h else 'v3'
    pr = re.search(r'primes=(\S+)', h); pr = pr[1] if pr else 'q=' + re.search(r'q=(\d+)', h)[1]
    pp = eng == 'v3' and any(int(re.match(r'(\d+)\^(\d+)', x)[2]) > 1 for x in pr.split(','))
    p2 = eng == 'v3' and any(x.startswith('2^') for x in pr.split(','))
    new = r['new here'].startswith('yes')
    tl = int(re.search(r'branch tree (\d+)', h)[1]); te = int(re.search(r'enumeration nodes (\d+)', h)[1])
    m = mine.get(rid)
    if m is None: st = 'not run'; info = {}; how = ''
    else:
        st = m['st']; info = kv(m['info'])
        how = (f"gen5 + Lat5 (exact LDL^T, integer enumeration), sym cut; primes={info.get('primes', '')} skipped={info.get('skipped', '')} "
               f"closed lattices {info.get('closed', '')}, enumeration nodes {info.get('enum', '')}, box points {info.get('boxpts', '')}, "
               f"cut by sum|c|<=k {info.get('abscut', '')}, {info.get('run', '')}; {m['src']}") if info else m['info']
    agree = 'agree' if st == 'NONE' else 'DISAGREE' if st == 'FOUND' else 'agree (dead by a self-inverse class)' if st == 'DEAD' else 'not decided'
    sflags = [mode, 'r>33' if rr > 33 else 'r<=33']
    if pp: sflags.append('prime-power')
    if p2: sflags.append('prime-2')
    if new: sflags.append('new')
    rows.append((rid, r['parameters'], mode, rr, eng, pr, 'yes' if new else 'no', r['class'], 'none', tl, te, st, agree, how))
    summ[agree] += 1
    for f in sflags + ['all']: strata[f][agree] += 1
    if mode == 'c' and new: strata['c new (the 95)'][agree] += 1
    if mode == 'ab' and rr > 33: strata['ab r>33'][agree] += 1
    if tl == 1 and info.get('closed') == '1' and rid in their_box:
        tb = {b for p, b in their_box[rid] if p == 1}
        if tb: single.append((rid, sorted(tb), int(info['boxpts'])))
with open(os.path.join(HERE, 'checked.tsv'), 'w', encoding='utf-8', newline='\n') as fo:
    fo.write("id\tparameters\tmode\tr\ttheir engine\ttheir primes\tnew\tclass\ttheir outcome\ttheir lattices\ttheir enumeration nodes\tmy status\tverdict\thow checked\n")
    for t in sorted(rows, key=lambda t: int(t[0][1:])): fo.write('\t'.join(map(str, t)) + '\n')
print('rows', len(rows), dict(summ))
for k in ['all', 'ab', 'c', 'd', 'r>33', 'r<=33', 'ab r>33', 'prime-power', 'prime-2', 'new', 'c new (the 95)']:
    print(f"  {k}: {dict(strata[k])}")
same = sum(1 for _, tb, mb in single if mb in tb)
print(f"single-lattice rows (both engines closed the row with one lattice): {len(single)}, box points equal on {same}")
for rid, tb, mb in single:
    if mb not in tb: print('   box points differ:', rid, 'theirs', tb, 'mine', mb)
und = [t for t in rows if t[12] not in ('agree', 'agree (dead by a self-inverse class)')]
for t in und[:60]: print('  ', t[0], t[1], t[2], 'r=' + str(t[3]), t[5], 'their lattices', t[9], '->', t[11], t[13][:160])
