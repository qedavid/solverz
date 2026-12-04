"""Per-Solution priority table over the three projects."""
import csv, os, collections, re
D = os.path.dirname(os.path.abspath(__file__)); P = os.path.normpath(os.path.join(D, '..', '..'))
O = list(csv.DictReader(open(os.path.join(P, 'instances.csv'), encoding='utf-8')))
tot = collections.Counter(r['solution'] for r in O if r['solution'])
def load(f): return list(csv.DictReader(open(os.path.join(D, f), encoding='utf-8'), delimiter='\t'))
M = {x['id'] for x in load('masselot-cases.tsv') if x['first'] == 'theirs'}
G = {x['id'] for x in load('gokanakonda-cases.tsv') if x['first'] == 'theirs'} | {x['our_id'] for x in load('tsv/gokanakonda-certificates.tsv') if x['our_solution']}
pr = {x['id']: x['first_public_record'] for x in load('tsv/4ndrxxs-priority-by-row.tsv')}
A_cert = {i for i, f in pr.items() if f == '4ndrxxs 2026-11-28'}; A_lik = {i for i, f in pr.items() if f.startswith('4ndrxxs 2026-11-28 unless')}
zrows = collections.defaultdict(set)
for r in O:
    if r['solution']: zrows[r['solution']].add(r['id'])
w = csv.writer(open(os.path.join(D, 'tsv', 'priority-by-solution.tsv'), 'w', newline='', encoding='utf-8'), delimiter='\t')
w.writerow(['Z', 'rows', 'masselot_first', 'gokanakonda_first', 'masselot_or_gokanakonda', '4ndrxxs_first_certain', '4ndrxxs_first_if_not_in_johnson_v1.0', 'masselot_ids', 'gokanakonda_ids_if_le_10', '4ndrxxs_ids'])
for z in sorted(zrows, key=lambda z: int(z[1:])):
    ids = zrows[z]; m = ids & M; g = ids & G; a1 = ids & A_cert; a2 = ids & A_lik
    if not (m or g or a1 or a2): continue
    key = lambda i: int(i[1:])
    row = [z, len(ids), len(m), len(g), len(m | g), len(a1), len(a2), ' '.join(sorted(m, key=key)), ' '.join(sorted(g, key=key)) if len(g) <= 10 else '', ' '.join(sorted(a1 | a2, key=key))]
    w.writerow(row); print(row[:7], row[7][:60], row[8][:60], row[9][:80])
