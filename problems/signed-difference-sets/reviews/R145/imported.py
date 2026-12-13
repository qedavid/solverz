import csv, json, re, subprocess, sys, collections
sys.stdout.reconfigure(encoding='utf-8')
W = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets'
P = 'problems/signed-difference-sets/lean/'
PUSH = {'2026-11-07': '63dc7a96', '2026-11-19': 'b6867622'}
def show(c, p): return subprocess.run(['git', '-C', W, 'show', c + ':' + p], capture_output=True).stdout.decode('utf-8', 'replace')
def closure(c):
    seen = set(); st = ['SignedDifferenceSets']
    while st:
        m = st.pop()
        if m in seen: continue
        seen.add(m)
        st += re.findall(r'^\s*(?:public\s+)?import\s+(SignedDifferenceSets[\w.]*)', show(c, P + m.replace('.', '/') + '.lean'), re.M)
    return seen
CL = {d: closure(c) for d, c in PUSH.items()}
print({d: len(s) for d, s in CL.items()})
C = list(csv.DictReader(open(r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked/cases.csv', encoding='utf-8', newline='')))
targets = [l.strip().split('|') for l in open('targets.txt', encoding='utf-8') if l.strip()]
res = collections.Counter()
for key, thm, d, src in targets:
    c = PUSH[d]
    g = subprocess.run(['git', '-C', W, 'grep', '-l', 'theorem ' + thm.split('.')[-1], c, '--', P], capture_output=True).stdout.decode().split()
    files = [x.split(':', 1)[1] for x in g]
    ns = '.'.join(thm.split('.')[:-1])
    f = next((x for x in files if ('namespace ' + ns) in show(c, x)), None)
    mod = f[len(P):-5].replace('/', '.') if f else None
    sorry = f and 'sorry' in show(c, f)
    res[(src, d, mod in CL[d] if mod else 'nofile', bool(sorry))] += 1
print(res)
