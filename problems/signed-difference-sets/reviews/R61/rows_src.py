# For each H90 row: which O3 run files say NONE, with detail (quotient or nodes).
import glob, os, re, sys
O3 = r'problems/signed-difference-sets/scratch/ideator/2026-11-17-deeper/O3-engines'
H = r'problems/signed-difference-sets/scratch/handover/rows/H90.tsv'
ids = [l.split('\t')[0] for l in open(H, encoding='utf-8')][1:]
keys = {l.split('\t')[0]: l.split('\t')[1] for l in open(H, encoding='utf-8')}
hits = {i: [] for i in ids}
for f in sorted(glob.glob(os.path.join(O3, 'runs', '*.tsv'))):
    nm = os.path.basename(f)
    if nm.startswith(('e1_', 'ctl_', 'val_', 'kills_', 'second_')): continue
    for l in open(f, encoding='utf-8'):
        a = l.rstrip('\n').split('\t')
        if len(a) >= 5 and a[0] in hits and a[3] == 'NONE':
            q = re.search(r'quotient=\[([\d,]+)\]', a[4]); nd = re.search(r'nodes=(\d+)', a[4])
            hits[a[0]].append('%s:%s' % (nm.replace('.tsv',''), ('Q[' + q.group(1) + ']') if q else ('dfs' + nd.group(1))))
for i in ids:
    print(i, keys[i], ' '.join(hits[i]))
