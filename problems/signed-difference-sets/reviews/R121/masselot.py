"""Masselot census (68 entries) against our instances.csv; verify their 16 witnesses with chk.py."""
import csv, json, glob, os, re, collections, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from chk import check_vector, check_array
import numpy as np
D = os.path.dirname(os.path.abspath(__file__)); P = os.path.normpath(os.path.join(D, '..', '..'))
M = os.path.join(D, 'raw', 'masselot', 'repo')
ours = {r['key']: r for r in csv.DictReader(open(os.path.join(P, 'instances.csv'), encoding='utf-8'))}
fp = {r['key']: r for r in csv.DictReader(open(os.path.join(D, 'firstpub.tsv'), encoding='utf-8'), delimiter='\t')}
cen = json.load(open(os.path.join(M, 'artifacts/census/current_census.json'), encoding='utf-8'))['entries']
THEIR_DATE = '2026-08-12'
def their_status(r): return 'exists' if r == 'EXISTS' else 'none' if r.startswith('NONEXISTENT') else 'open'
# witnesses
wit = {}
for f in glob.glob(os.path.join(M, 'artifacts/witnesses/*.json')):
    d = json.load(open(f, encoding='utf-8')); key = d['instance']; ms = d['group_invariant_factors']
    v, k, lam = map(int, re.match(r'SDS\((\d+),(\d+),(-?\d+)', key).groups())
    r1 = check_vector(ms, k, lam, d['coefficient_vector'])
    # independent second reading: positive_set / negative_set coordinates
    A = np.zeros(ms, dtype=int); ok2 = 'ok'
    for s, L in ((1, d['positive_set']), (-1, d['negative_set'])):
        for e in L:
            e = tuple(e) if isinstance(e, list) else tuple(np.unravel_index(e, ms))
            if A[e] != 0: ok2 = 'dup'
            A[e] = s
    r2 = check_array(ms, k, lam, A) if ok2 == 'ok' else ok2
    same = bool((A.ravel() == np.array(d['coefficient_vector'])).all())
    wit[key] = (r1, r2, same, os.path.relpath(f, D).replace(chr(92), chr(47)))
rows = []; cnt = collections.Counter()
for e in cen:
    key = e['name']; o = ours.get(key); ts = their_status(e['result'])
    if o is None: cls = 'not in ours'
    elif ts == 'open' and o['status'] == 'open': cls = 'both open'
    elif ts == 'open': cls = 'ours only'
    elif o['status'] == 'open': cls = 'theirs only'
    elif o['status'] == ts: cls = 'agree'
    else: cls = 'CONFLICT'
    cnt[cls] += 1
    f = fp.get(key, {})
    first = '' if cls not in ('agree', 'CONFLICT') else ('theirs' if (f.get('first_push_date') or '9999') > THEIR_DATE else 'ours')
    if cls == 'theirs only': first = 'theirs'
    w = wit.get(key, ('', '', '', ''))
    rows.append([o['id'] if o else '', key, o['status'] if o else '', ts, e['result'], cls, o['solution'] if o else '', o['lean'] if o else '',
                 f.get('first_push_date', ''), THEIR_DATE, first, w[0], w[1], w[3]])
    if first: cnt['first:' + first] += 1
w = csv.writer(open(os.path.join(D, 'masselot-cases.tsv'), 'w', newline='', encoding='utf-8'), delimiter='\t')
w.writerow(['id', 'key', 'our_status', 'their_status', 'their_result', 'class', 'our_solution', 'our_lean', 'our_first_push', 'their_date', 'first', 'my_check_vector', 'my_check_PN_sets', 'witness_file'])
w.writerows(rows)
print(cnt); print('witnesses', len(wit), collections.Counter((a, b, c) for a, b, c, _ in wit.values()))
print('Z', collections.Counter(r[6] for r in rows if r[5] == 'agree'))
print('their witnesses not in census EXISTS:', [k for k in wit if their_status(next((e['result'] for e in cen if e['name'] == k), '')) != 'exists'])
