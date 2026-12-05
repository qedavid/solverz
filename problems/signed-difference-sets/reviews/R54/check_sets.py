# check_sets.py: every set of the round's sets.tsv, exactly, with my own code (numpy integer correlation on the
# group array; no code shared with eng/check_set.py). Also: the key is the one instances.csv has for that id, and the
# row is open there. Appends to checked.tsv.
import csv, re, sys
import numpy as np
SETS = '../../ideator/2026-11-15-ant/sets.tsv'
INST = 'problems/signed-difference-sets/instances.csv'
inst = {r[0]: r for r in csv.reader(open(INST, encoding='utf-8'))}
def parse_key(key):
    m = re.match(r'SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)', key)
    return int(m.group(1)), int(m.group(2)), int(m.group(3)), [int(x) for x in m.group(4).split(',')]
rows = list(csv.reader(open(SETS, encoding='utf-8'), delimiter='\t'))[1:]
bad = 0; lines = []
for r in rows:
    rid, key, digits, new = r[0], r[1], r[2], r[4]
    v, k, lam, inv = parse_key(key)
    ok = True; why = []
    if int(np.prod(inv)) != v or len(digits) != v: ok = False; why.append('length')
    D = np.array([{'+': 1, '-': -1, '0': 0}[c] for c in digits], dtype=np.int64).reshape(inv)    # C order = lexicographic
    if int(np.abs(D).sum()) != k: ok = False; why.append('support %d' % int(np.abs(D).sum()))
    # C[g] = sum_x D[x + g] D[x]
    C = np.zeros(inv, dtype=np.int64)
    for idx in np.ndindex(*inv):
        sh = D
        for ax, s in enumerate(idx): sh = np.roll(sh, -s, axis=ax)
        C[idx] = int((sh * D).sum())
    want = np.full(inv, lam, dtype=np.int64); want[tuple([0] * len(inv))] = k
    nb = int((C != want).sum())
    if nb: ok = False; why.append('%d bad differences' % nb)
    ikey = inst.get(rid, [None, None])[1]; istat = inst.get(rid, [None] * 4)[3]
    if ikey != key: ok = False; why.append('key mismatch with instances.csv: %s' % ikey)
    bad += not ok
    isnew = not new.startswith('join.md had')
    lines.append('\t'.join(['set', rid, key + (', new' if isnew else ', join had one') + ', instances.csv status ' + str(istat), 'set', 'valid SDS' if ok else 'INVALID: ' + '; '.join(why), 'EQUAL' if ok else 'DIFFERENT', 'exact autocorrelation of the stored digits, k and lambda at every difference, key against instances.csv (check_sets.py)', '0']))
with open('checked.tsv', 'a', encoding='utf-8') as f: f.write('\n'.join(lines) + '\n')
print(len(rows), 'sets,', sum(1 for l in lines if ', new' in l), 'new,', bad, 'bad')
import collections
print(collections.Counter(l.split('\t')[2].split('status ')[1] for l in lines))
