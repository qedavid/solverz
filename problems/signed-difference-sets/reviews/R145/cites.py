import os, re, sys, glob, csv, io, subprocess
sys.stdout.reconfigure(encoding="utf-8")
P = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'p2', 'sections')
W = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets'
tsv = subprocess.run(['git', '-C', W, 'show', 'af57786f:problems/signed-difference-sets/papers/P2/zenodo/methods.tsv'], capture_output=True).stdout.decode('utf-8')
M = list(csv.DictReader(io.StringIO(tsv), delimiter='\t'))
BS = chr(92)
files = {os.path.basename(f): open(f, encoding='utf-8').read().split('\n') for f in glob.glob(os.path.join(P, '*.tex'))}
lo, hi, after = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
seen = set()
for m in M[lo:hi]:
    lab = m['paper_label']
    print('##', m['code'], '|', m['credit'][:140])
    if lab in seen: print('   (same label as above)'); continue
    seen.add(lab)
    for f, L in files.items():
        hit = [i for i, l in enumerate(L) if BS + 'label{' + lab + '}' in l]
        if not hit: continue
        i = hit[0]
        e = next((j for j in range(i, len(L)) if L[j].startswith(BS + 'end{')), i)
        # stop the window at the next labelled statement
        stop = next((j for j in range(e + 1, min(len(L), e + after)) if re.match(r'.' + 'begin{(theorem|proposition|corollary|lemma|result)', L[j])), e + after)
        for j in range(max(0, i - 4), min(len(L), stop)):
            if 'cite' in L[j] or 'also in' in L[j] or 'new' in L[j].lower().split() or 'independ' in L[j]:
                print('   %s:%d %s' % (f, j + 1, L[j][:250]))
