"""Extract every public theorem of 4ndrxxs designs/*.lean whose statement fixes (v, k, lam); map to our rows."""
import os, re, csv, glob, collections, sys
D = os.path.dirname(os.path.abspath(__file__)); P = os.path.normpath(os.path.join(D, '..', '..'))
src = open(os.path.join(D, 'thm4n.py'), encoding='utf-8').read().split('KEY = ')[0]; ns = {'__file__': os.path.join(D, 'thm4n.py')}; exec(src, ns)
hyp, paley = ns['hyp'], ns['paley']
ours = list(csv.DictReader(open(os.path.join(P, 'instances.csv'), encoding='utf-8')))
byvkl = collections.defaultdict(list)
for r in ours:
    v, k, l = map(int, re.match(r'SDS\((\d+),(\d+),(-?\d+),', r['key']).groups()); byvkl[(v, k, l)].append(r)
TH = re.compile(r'^(?:theorem|lemma)\s+(\S+)(.*?):=', re.S | re.M)
out = []
for f in sorted(glob.glob(os.path.join(D, 'raw', '4ndrxxs', 'repo', 'designs', '*.lean'))):
    s = open(f, encoding='utf-8').read()
    for m in TH.finditer(s):
        name, stmt = m.group(1), re.sub(r'\s+', ' ', m.group(2))
        if 'IsSDS' not in stmt: continue
        cards = re.findall(r'card G ?= ?(\d+)', stmt); isds = re.findall(r'IsSDS \(?(-?\d+)\)? \(?(-?\d+)\)?', stmt)
        zm = re.findall(r'f ?: ?((?:ZMod \d+ ?× ?)*ZMod \d+) ?→ ?ℤ', stmt)
        if not isds: continue
        neg = '¬' in stmt
        for k, l in isds:
            v = int(cards[0]) if cards else None; grp = 'any abelian, |G|=%s' % v if cards else ''
            if zm and not cards:
                ms = [int(x) for x in re.findall(r'ZMod (\d+)', zm[0])]; v = 1
                for x in ms: v *= x
                grp = zm[0]
            if v is None: continue
            k, l = int(k), int(l); h = hyp(v, k, l)
            rows = byvkl.get((v, k, l), [])
            out.append([os.path.basename(f), name, v, k, l, grp, 'neg' if neg else 'pos', ';'.join('p=%d,s=%d' % x for x in h) or 'outside main theorem',
                        ' '.join(r['id'] for r in rows), ' '.join(r['status'] for r in rows)])
w = csv.writer(open(os.path.join(D, '4ndrxxs-lean-specific.tsv'), 'w', newline='', encoding='utf-8'), delimiter='\t')
w.writerow(['file', 'theorem', 'v', 'k', 'lam', 'group', 'kind', 'main_theorem_hyp', 'our_rows', 'our_status']); w.writerows(out)
print(len(out), 'specific statements;', sum(1 for o in out if o[8]), 'hit table rows')
for o in out:
    if o[8] and o[7] == 'outside main theorem': print(o)
print('in table & covered by main theorem:', sum(1 for o in out if o[8] and o[7] != 'outside main theorem'))
print('with group not "any abelian":', [o[:6] for o in out if o[8] and not o[5].startswith('any')])
