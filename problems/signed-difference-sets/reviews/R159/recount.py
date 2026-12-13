"""R159: recount Figure 1's bars and labels and Table 16's first-record columns from data/cases.tsv, independently of numbers.py/census.py/figures.py."""
import csv, collections, re, sys
rows = list(csv.DictReader(open(sys.argv[1], encoding='utf-8'), delimiter='\t'))
ref = [r for r in rows if r['gordon_v2.0'] == 'Open']
print('open in v2.0', len(ref))
BANDS = [(0,100),(100,200),(200,300),(300,400),(400,500)]
def band(r):
    v = int(re.match(r'SDS\((\d+),', r['key']).group(1))
    (i,) = [i for i,(lo,hi) in enumerate(BANDS) if lo <= v < hi]
    return i
bars = [collections.Counter() for _ in BANDS]
nosrc = collections.Counter()
for r in ref:
    c = r['census']
    seg = {'ours':'ours','not-settled':'open','published':'verified','johnson':'verified'}[c]
    bars[band(r)][seg] += 1
    if c == 'not-settled' and not r['claims'].strip():
        nosrc[band(r)] += 1
for i,b in enumerate(bars):
    print(i, dict(b), sum(b.values()), 'no claims at all:', nosrc[i])
print('not-settled with empty claims', sum(nosrc.values()))
ours = [r for r in ref if r['census'] == 'ours']
print('ours', len(ours), 'with set', sum(r['status']=='exists' for r in ours))
fp = collections.Counter(r['first_public'] for r in ours)
fps = collections.Counter(r['first_public'] for r in ours if r['status']=='exists')
print('first public cases', fp.most_common())
print('first public sets', fps.most_common())
