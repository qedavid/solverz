import re, sys, glob, csv, io, subprocess
sys.stdout.reconfigure(encoding="utf-8")
P = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/release-v1.0/refuter/p2/sections/'
W = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets'
tsv = subprocess.run(['git', '-C', W, 'show', 'af57786f:problems/signed-difference-sets/papers/P2/zenodo/methods.tsv'], capture_output=True).stdout.decode('utf-8')
M = list(csv.DictReader(io.StringIO(tsv), delimiter='\t'))
lines = []
for f in sorted(glob.glob(P + '*.tex')):
    for i, l in enumerate(open(f, encoding='utf-8').read().split('\n')):
        lines.append((f.split('/')[-1], i + 1, l))
lo, hi = int(sys.argv[1]), int(sys.argv[2])
ctx = int(sys.argv[3]) if len(sys.argv) > 3 else 6
for m in M[lo:hi]:
    lab = m['paper_label']
    hits = [j for j, (f, n, l) in enumerate(lines) if '\label{' + lab + '}' in l]
    print('##', m['code'], '|', m['name'], '|', m['credit'], '|', lab, '| hits', len(hits))
    for j in hits[:1]:
        for k in range(max(0, j - 2), min(len(lines), j + ctx)):
            f, n, l = lines[k]
            print('  %s:%d %s' % (f, n, l[:300]))
