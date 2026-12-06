"""Problem 4: cases not settled here with |s| = k-2 (s^2 = n + lambda v), and those open in every source."""
import csv, os, re, math
P2 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'papers', 'P2')
rows = list(csv.DictReader(open(os.path.join(P2,'data','cases.tsv'),encoding='utf-8'), delimiter='\t'))
KEY = re.compile(r'SDS\((\d+),(-?\d+),(-?\d+),')
def par(r):
    v,k,l = map(int, KEY.match(r['key']).groups()); return v,k,l
ns = [r for r in rows if r['census']=='not-settled']
print('not settled', len(ns), 'open everywhere (no claims)', sum(1 for r in ns if not r['claims'] or all(c.split(':')[0] in ('gordon-v2.0',) for c in r['claims'].split(';'))))
def om(r):
    v,k,l = par(r); s2 = k-l+l*v
    s = math.isqrt(s2) if s2>=0 else -1
    return s*s==s2 and s == k-2
a = [r for r in ns if om(r)]
print('one minus, not settled', len(a))
print('first_public empty among them', sum(1 for r in a if r['first_public']==''))
print('first_public empty overall in not-settled', sum(1 for r in ns if r['first_public']==''))
print('claims values among one-minus:', sorted({c.split(':')[0]+':'+c.split(':')[1] for r in a for c in r['claims'].split(';') if c}))
