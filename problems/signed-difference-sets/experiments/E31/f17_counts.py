"""Recount F17's claims from scratch/transfer predictions: rows reached, rows reached from another group's object,
status of reached rows in instances.csv, and overlap with the 142 transfer-method sets of P2's methods.tsv."""
import json, csv, re, collections
T = 'experiments/E31/'  # was scratch/transfer/; the files are copied here unchanged
pred = collections.defaultdict(list)
for f in ['pred_scan_460.json', 'pred_scan2_16.json', 'pred_scan_only_500.json']:
    for row, hits in json.load(open(T + f)).items():
        pred[row] += hits
status = {r['id']: r['status'] for r in csv.DictReader(open('instances.csv', encoding='utf-8'))}
key = {r['id']: r['key'] for r in csv.DictReader(open('instances.csv', encoding='utf-8'))}
obj_row = {}
for line in open('objects/_objects.md', encoding='utf-8'):
    m = re.match(r'\| (O\d+) \|[^|]*\|[^|]*\| (N\d+)', line)
    if m: obj_row[m.group(1)] = m.group(2)
print('rows reached', len(pred), collections.Counter(status.get(r, '?') for r in pred))
other = {r for r, hs in pred.items() if any(obj_row.get(h[0]) != r for h in hs)}
own_only = set(pred) - other
print('reached from an object stored for another row', len(other), '; only from own object', len(own_only))
# same group? the object's own row may be a different row id with the same group key
def grp(r): return key[r].split('[')[-1] if r in key else '?'
other_grp = {r for r, hs in pred.items() if any(grp(obj_row.get(h[0], '')) != grp(r) for h in hs if h[0] in obj_row)}
print('reached from an object on a different group', len(other_grp))
meth = list(csv.DictReader(open('papers/P2/data/existence/methods.tsv', encoding='utf-8'), delimiter='\t'))
tr = [m for m in meth if m['method_class'].startswith('transfer through')]
idx2 = [m for m in tr if 'order 2' in m['method']]
print('transfer-method sets', len(tr), 'index 2', len(idx2))
print('transfer-method rows reached by the theorem from another group:', sum(m['id'] in other_grp for m in tr),
      '; at all:', sum(m['id'] in pred for m in tr))
print('index-2 rows reached from another group:', sum(m['id'] in other_grp for m in idx2))
print('rows of all 477 sets reached from another group:', sum(m['id'] in other_grp for m in meth))
print('open rows reached:', [r for r in pred if status.get(r) == 'open'])
