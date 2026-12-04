"""Gokanakonda: 40 proposed updates against our instances.csv; verify all their witness files."""
import csv, json, glob, os, re, sys, collections
D = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, D)
from chk import check_array
import numpy as np
P = os.path.normpath(os.path.join(D, '..', '..')); G = os.path.join(D, 'raw', 'gokanakonda', 'repo')
ours = {r['key']: r for r in csv.DictReader(open(os.path.join(P, 'instances.csv'), encoding='utf-8'))}
fp = {r['key']: r for r in csv.DictReader(open(os.path.join(D, 'firstpub.tsv'), encoding='utf-8'), delimiter='\t')}
THEIR_DATE = '2026-09-13'

def walsh_auto(c):
    """Exact integer autocorrelation on Z_2^n (index = bit label, xor): WHT, square, inverse WHT / v."""
    a = np.array(c, dtype=np.int64); n = len(a); h = 1
    while h < n:
        a = a.reshape(-1, 2, h); a = np.stack([a[:, 0] + a[:, 1], a[:, 0] - a[:, 1]], axis=1).reshape(n); h *= 2
    b = a * a; h = 1
    while h < n:
        b = b.reshape(-1, 2, h); b = np.stack([b[:, 0] + b[:, 1], b[:, 0] - b[:, 1]], axis=1).reshape(n); h *= 2
    assert (b % n == 0).all(); return b // n

def check_2group(v, k, lam, c):
    c = np.array(c, dtype=np.int64); n = v.bit_length() - 1
    if len(c) != v or 2 ** n != v: return 'bad length'
    if not np.isin(c, [-1, 0, 1]).all(): return 'bad coefficient'
    if int((c != 0).sum()) != k: return 'support %d' % int((c != 0).sum())
    au = walsh_auto(c); res = 'walsh:%d bad' % (int((au[1:] != lam).sum()) + int(au[0] != k))
    if k <= 6000 or v <= 6000:
        res += ';' + check_array([2] * n, k, lam, c.reshape([2] * n))
    return 'ok' if res.replace(';ok', '') == 'walsh:0 bad' else res

wrows = []
for f in sorted(glob.glob(os.path.join(G, 'results', '*_q*.txt')) + glob.glob(os.path.join(G, 'results', '*_q*.json'))):
    if f.endswith('.json'):
        d = json.load(open(f, encoding='utf-8')); v, k, lam, c = d['v'], d['k'], d['lambda'], d['coefficients']
        if 'plus' in d:  # second reading from plus/minus labels
            c2 = [0] * v
            for x in d['plus']: c2[x] = 1
            for x in d['minus']: c2[x] = -1
            assert c2 == list(c), f
    else:
        t = open(f, encoding='utf-8').read().split(); v, k, lam = map(int, t[:3]); c = list(map(int, t[3:]))
    r = check_2group(v, k, lam, c)
    wrows.append([os.path.basename(f), v, k, lam, r]); print(os.path.basename(f), v, k, lam, r, flush=True)
# the 40 proposed updates
up = json.load(open(os.path.join(G, 'results', 'PROPOSED_DATABASE_UPDATES.json'), encoding='utf-8'))['updates']
rows = []; cnt = collections.Counter()
for key, u in up.items():
    o = ours.get(key); ts = {'Yes': 'exists', 'No': 'none'}[u['status']]
    cls = 'not in ours' if o is None else 'theirs only' if o['status'] == 'open' else 'agree' if o['status'] == ts else 'CONFLICT'
    setres = ''
    if 'sets' in u:
        v, k, lam = map(int, re.match(r'SDS\((\d+),(\d+),(-?\d+)', key).groups())
        for PL, NL in u['sets']:
            A = np.zeros([2] * 6, dtype=int)
            for e in PL: A[tuple(reversed(e))] = 1   # digits least significant first
            for e in NL: A[tuple(reversed(e))] = -1
            setres = check_array([2] * 6, k, lam, A)
    f = fp.get(key, {}); first = 'theirs' if cls == 'theirs only' or (cls in ('agree', 'CONFLICT') and (f.get('first_push_date') or '9999') > THEIR_DATE) else ''
    cnt[cls] += 1; cnt['first:' + first] += 1
    rows.append([o['id'] if o else '', key, o['status'] if o else '', ts, cls, o['solution'] if o else '', o['lean'] if o else '', f.get('first_push_date', ''), THEIR_DATE, first, setres, u['comment']])
w = csv.writer(open(os.path.join(D, 'gokanakonda-cases.tsv'), 'w', newline='', encoding='utf-8'), delimiter='\t')
w.writerow(['id', 'key', 'our_status', 'their_status', 'class', 'our_solution', 'our_lean', 'our_first_push', 'their_date', 'first', 'my_check_of_their_set', 'their_reason'])
w.writerows(rows)
w = csv.writer(open(os.path.join(D, 'gokanakonda-witnesses.tsv'), 'w', newline='', encoding='utf-8'), delimiter='\t')
w.writerow(['file', 'v', 'k', 'lambda', 'my_check']); w.writerows(wrows)
print(cnt); print(collections.Counter(r[5] for r in rows)); print([r[10] for r in rows if r[10]])
