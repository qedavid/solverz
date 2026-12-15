import os
import re, sys, glob, csv, io, subprocess
sys.stdout.reconfigure(encoding="utf-8")
P = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/release-v1.0/refuter/p2/sections/'
W = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets'
tsv = subprocess.run(['git', '-C', W, 'show', 'af57786f:problems/signed-difference-sets/papers/P2/zenodo/methods.tsv'], capture_output=True).stdout.decode('utf-8')
M = list(csv.DictReader(io.StringIO(tsv), delimiter='\t'))
text = {os.path.basename(f): open(f, encoding='utf-8').read() for f in glob.glob(P + '*.tex')}
for m in M:
    lab = m['paper_label']; out = '-'
    for f, s in text.items():
        i = s.find(chr(92)+"label{" + lab + '}')
        if i < 0: continue
        b = s.rfind(chr(92)+"begin{", 0, i); seg = s[b:i]
        line = s[:i].count('\n') + 1
        out = '%s:%d %s' % (f, line, re.sub(r'\s+', ' ', seg)[:200])
        # citations within the statement's first 1500 chars after label
        e = s.find(chr(92)+"end{", i)
        body = s[i:e]
        cites = re.findall(r'cite(?:[[^]]*])?{([^}]*)}', body)
        if cites: out += ' | body cites: ' + ','.join(cites)
        break
    print('%-13s %-48s || %s\n     => %s' % (m['code'], m['credit'][:110], m['name'][:40], out))
