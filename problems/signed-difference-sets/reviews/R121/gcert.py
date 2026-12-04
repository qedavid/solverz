"""Gokanakonda's 3,065 arithmetic certificates (results/arithmetical_residue_candidates.json) against our rows."""
import os, csv, json, collections, re, sys
D = os.path.dirname(os.path.abspath(__file__)); P = os.path.normpath(os.path.join(D, '..', '..'))
src = open(os.path.join(D, 'gthm.py'), encoding='utf-8').read().split('rows = list(')[0]; ns = {'__file__': os.path.join(D, 'gthm.py')}; exec(src, ns)
applies = ns['applies']
d = json.load(open(os.path.join(D, 'raw/gokanakonda/repo/results/arithmetical_residue_candidates.json'), encoding='utf-8'))
O = {r['key']: r for r in csv.DictReader(open(os.path.join(P, 'instances.csv'), encoding='utf-8'))}
fp = {r['key']: r['first_push_date'] for r in csv.DictReader(open(os.path.join(D, 'firstpub.tsv'), encoding='utf-8'), delimiter='\t')}
c = collections.Counter(); z = collections.Counter(); bad = []
w = csv.writer(open(os.path.join(D, 'tsv', 'gokanakonda-certificates.tsv'), 'w', newline='', encoding='utf-8'), delimiter='\t')
w.writerow(['key', 'p', 'j', 'E', 'our_id', 'our_status', 'source', 'our_solution', 'our_first_push', 'my_check_of_hypotheses'])
for x in d:
    o = O.get(x['key']); ok = x['p'] in applies(x['key']) and pow(x['p'], x['j'], x['E']) == x['E'] - 1
    if not ok: bad.append(x['key'])
    st = o['status'] if o else 'not in ours'; c[(st, o['source'].split('@')[0] if o else '-')] += 1
    if o and o['solution']: z[o['solution']] += 1
    w.writerow([x['key'], x['p'], x['j'], x['E'], o['id'] if o else '', st, o['source'] if o else '', o['solution'] if o else '', fp.get(x['key'], ''), 'ok' if ok else 'FAIL'])
print(dict(c)); print(dict(z)); print('hypothesis failures', len(bad), bad[:5])
