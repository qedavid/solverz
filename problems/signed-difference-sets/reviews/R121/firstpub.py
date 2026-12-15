"""For every row of our instances.csv: first push (GitHub PushEvent head) whose instances.csv gives it its current status."""
import csv, os, sys
D = os.path.dirname(os.path.abspath(__file__))
P = os.path.normpath(os.path.join(D, '..', '..'))
pushes = [l.rstrip('\n').split('\t') for l in open(os.path.join(D, 'push', 'pushes.tsv'))]
now = {r['key']: r for r in csv.DictReader(open(os.path.join(P, 'instances.csv'), encoding='utf-8'))}
first = {}
for date, ref, head in pushes:
    f = os.path.join(D, 'push', 'inst_%s.csv' % head[:8])
    if not os.path.exists(f): continue
    for r in csv.DictReader(open(f, encoding='utf-8')):
        k = r['key']
        if k in first or k not in now: continue
        if r['status'] != 'open' and r['status'] == now[k]['status']:
            first[k] = (date, head[:8], ref)
w = csv.writer(open(os.path.join(D, 'firstpub.tsv'), 'w', newline='', encoding='utf-8'), delimiter='\t')
w.writerow(['id', 'key', 'status', 'solution', 'first_push_date', 'first_push_head'])
for k, r in now.items():
    d = first.get(k, ('', '', ''))
    w.writerow([r['id'], k, r['status'], r['solution'], d[0], d[1]])
print(len(first), 'rows with a pushed current status')
