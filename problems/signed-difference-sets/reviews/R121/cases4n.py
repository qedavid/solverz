"""4ndrxxs: rows of our table decided by norm_cofactor_through_thirty or by a specific theorem; compare, priority."""
import os, re, csv, collections
D = os.path.dirname(os.path.abspath(__file__)); P = os.path.normpath(os.path.join(D, '..', '..'))
src = open(os.path.join(D, 'thm4n.py'), encoding='utf-8').read().split('KEY = ')[0]; ns = {'__file__': os.path.join(D, 'thm4n.py')}; exec(src, ns)
hyp, paley = ns['hyp'], ns['paley']
THEIR = '2026-11-28T02:09:07Z'
ours = list(csv.DictReader(open(os.path.join(P, 'instances.csv'), encoding='utf-8')))
fp = {r['key']: r for r in csv.DictReader(open(os.path.join(D, 'firstpub.tsv'), encoding='utf-8'), delimiter='\t')}
spec = collections.defaultdict(list)
for r in csv.DictReader(open(os.path.join(D, '4ndrxxs-lean-specific.tsv'), encoding='utf-8'), delimiter='\t'):
    for i in r['our_rows'].split():
        if r['main_theorem_hyp'] == 'outside main theorem' or True: spec[i].append(r['theorem'])
lean_ids = set()
import glob
for f in glob.glob(os.path.join(D, 'raw', '4ndrxxs', 'repo', 'designs', '*.lean')):
    lean_ids |= set(re.findall(r'(?<![A-Za-z0-9])N(\d{2,6})(?![0-9])', open(f, encoding='utf-8').read()))
rows = []; c = collections.Counter(); zc = collections.defaultdict(collections.Counter)
for r in ours:
    v, k, l = map(int, re.match(r'SDS\((\d+),(\d+),(-?\d+),', r['key']).groups())
    h = hyp(v, k, l); sp = spec.get(r['id'], [])
    if not h and not sp: continue
    if h: ts = 'exists' if any(paley(v, k, l, p, s) for p, s in h) else 'none'; how = 'norm_cofactor_through_thirty ' + ';'.join('p=%d,s=%d' % x for x in h)
    else: ts = 'none'; how = ''
    if sp: how = (how + ' + ' if how else '') + ','.join(sp)
    st = r['status']; src = r['source'].split('@')[0]
    cls = 'theirs only' if st == 'open' else 'agree' if st == ts else 'CONFLICT'
    owner = 'Gordon' if src in ('Yes', 'No', 'All') else 'He-Wu' if r['evidence'].startswith('He-Wu') else 'ours'
    f = fp[r['key']]['first_push_date']
    first = 'theirs' if cls == 'theirs only' else (owner if owner in ('Gordon', 'He-Wu') else ('ours' if f and f < THEIR else 'theirs'))
    c[(cls, owner, first)] += 1
    if r['solution']: zc[r['solution']][first] += 1
    rows.append([r['id'], r['key'], st, ts, cls, owner, r['solution'], r['lean'] != '', f, THEIR, first, 'yes' if r['id'][1:] in lean_ids else '', how])
w = csv.writer(open(os.path.join(D, '4ndrxxs-cases.tsv'), 'w', newline='', encoding='utf-8'), delimiter='\t')
w.writerow(['id', 'key', 'our_status', 'their_status', 'class', 'row_owner', 'our_solution', 'our_lean', 'our_first_push', 'their_push', 'first', 'our_N_id_named_in_their_lean', 'their_route'])
w.writerows(rows)
for x in sorted(c.items()): print(x)
print('rows', len(rows), 'N-ids named in their Lean:', len(lean_ids), 'of which rows here:', sum(1 for r in rows if r[11]))
print('first=theirs by Z:', {z: dict(v) for z, v in sorted(zc.items(), key=lambda t: int(t[0][1:])) if v['theirs']})
print('Z totals:', ', '.join('%s %d' % (z, sum(v.values())) for z, v in sorted(zc.items(), key=lambda t: -sum(t[1].values()))))
