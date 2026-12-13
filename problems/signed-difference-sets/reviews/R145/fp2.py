import csv, collections, sys
sys.stdout.reconfigure(encoding='utf-8')
C = list(csv.DictReader(open(r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked/cases.csv', encoding='utf-8', newline='')))
J = {r['key']: r for r in csv.DictReader(open('johnson-v1.1.tsv', encoding='utf-8', newline=''), delimiter='\t')}
G = {r['key']: r for r in csv.DictReader(open('gordon-v2.tsv', encoding='utf-8', newline=''), delimiter='\t')}
print('gordon v2 statuses', collections.Counter(r['status'] for r in G.values()))
print('johnson verdicts', collections.Counter((r['verdict'], r['first_version']) for r in J.values()))
JD = {'v1.0': '2026-11-25', 'v1.1': '2026-11-29'}
out = collections.Counter(); ex = []
for r in C:
    k, fp, fd, ans = r['gordon_key'], r['first_public'], r['first_public_date'], r['answer']
    if not k: continue
    j = J.get(k); g = G.get(k)
    # Johnson
    if fp.startswith('Johnson'):
        v = 'v1.0' if 'v1.0' in fp else 'v1.1'
        ok = j and j['verdict'] == ans and j['first_version'] == v
        out[('johnson row consistent', bool(ok))] += 1
        if not ok and len(ex) < 5: ex.append(('J', k, fp, j))
    elif j and j['verdict'] == ans and JD[j['first_version']] < fd:
        out[('Johnson earlier than credited', fp[:25])] += 1; ex.append(('Jearlier', k, fp[:20], fd, j['first_version']))
    elif j and j['verdict'] not in (ans, '') :
        out[('Johnson disagrees', j['verdict'])] += 1; ex.append(('Jdisagree', k, ans, j['verdict']))
    # Gordon v2.0 (2026-11-12)
    gs = g['status'] if g else None
    gans = {'Yes': 'exists', 'No': 'none'}.get(gs)
    if fp.startswith('Gordon, La Jolla'):
        out[('gordon row consistent', gans == ans)] += 1
    elif gans and gans == ans and '2026-11-12' < fd:
        out[('Gordon v2 earlier than credited', fp[:25])] += 1; ex.append(('Gearlier', k, fp[:20], fd))
    elif gans and gans != ans:
        out[('Gordon v2 disagrees', gs)] += 1; ex.append(('Gdisagree', k, ans, gs))
for k, n in sorted(out.items(), key=str): print(n, k)
for e in ex[:15]: print(e)
