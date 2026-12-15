import csv, re, subprocess, sys, json
sys.stdout.reconfigure(encoding='utf-8')
W = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets'
P = 'problems/signed-difference-sets/lean/'
idx = json.load(open('idx.json', encoding='utf-8'))
def show(c, p): return subprocess.run(['git', '-C', W, 'show', c + ':' + p], capture_output=True).stdout.decode('utf-8', 'replace')
def closure(c):
    seen = set(); st = ['SignedDifferenceSets']
    while st:
        m = st.pop()
        if m in seen: continue
        seen.add(m); st += re.findall(r'^\s*(?:public\s+)?import\s+(SignedDifferenceSets[\w.]*)', show(c, P + m.replace('.', '/') + '.lean'), re.M)
    return seen
CL = {c: closure(c) for c in ('b6867622', '3a39ca8c', 'ef1a05f5')}
C = {(r['gordon_key'] or r['set_file']): r for r in csv.DictReader(open(r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked/cases.csv', encoding='utf-8', newline=''))}
lp = list(csv.DictReader(io := open('late-pushes.tsv', encoding='utf-8') if False else subprocess.run(['git', '-C', W, 'show', 'af57786f:problems/signed-difference-sets/papers/P2/zenodo/late-pushes.tsv'], capture_output=True).stdout.decode().splitlines(), delimiter='\t'))
for r in lp:
    k = r['key']
    row = C.get(k) or next(v for v in C.values() if v['set_file'] == 'sets/' + k + '.txt')
    f = idx[row['lean_theorem']][0][0]
    mod = f[:-5].replace('/', '.')
    same = show(r['commit'], P + f) == open(r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked/' + f, encoding='utf-8', newline='').read()
    print(k, r['date'], r['commit'], '| csv', row['first_public'][:12], row['first_public_date'], '| imported at 11-19:', mod in CL['b6867622'], 'at 11-30:', mod in CL['3a39ca8c'], 'at 12-04:', mod in CL['ef1a05f5'], '| file same as shipped at commit:', same)
