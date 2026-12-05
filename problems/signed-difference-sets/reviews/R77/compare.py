"""Compare the refuter's per-row verdicts (indep_*.jsonl) with scratch/ideator/g3/allopen.tsv."""
import json, sys, ast, collections
from rows import ROOT
ide = {}
for l in open(ROOT + '/scratch/ideator/g3/allopen.tsv'):
    r = l.rstrip('\n').split('\t')
    ide[r[0]] = (r[3], r[4], ast.literal_eval(r[5]))
mine = collections.defaultdict(dict)
for f in sys.argv[1:]:
    for l in open(f):
        d = json.loads(l); mine[d['id']][d['p']] = d
def verdict(ds):
    if any(d.get('P') for d in ds): return 'P'
    if any(d.get('W') == 'dead' for d in ds): return 'T1'
    if any(d.get('T6') == 'dead' for d in ds): return 'T6'
    if any('Z' in d for d in ds): return 'cap'
    return 'alive'
tally = collections.Counter(); diffs = []
for rid, (fam, best, res) in ide.items():
    ds = list(mine.get(rid, {}).values())
    mv = verdict(ds) if ds else 'missing'
    # ideator's per-p: st1 (T1), st2 (T1+T2+T5), st6
    tally[(fam, best, mv)] += 1
    if (best == 'T1' and mv not in ('P', 'T1')) or (best == 'alive' and mv not in ('alive', 'cap')) or (mv in ('P','T1') and best != 'T1'):
        diffs.append((rid, fam, best, mv, res, [(d['p'], d.get('nZ'), d.get('W'), d.get('T6')) for d in ds]))
for key in sorted(tally): print(key, tally[key])
print('P rows:', collections.Counter(ide[r][0] for r in mine if verdict(list(mine[r].values())) == 'P'))
for d in diffs: print('DIFF', d)
