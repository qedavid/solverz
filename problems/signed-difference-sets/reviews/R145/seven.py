import csv, re, subprocess, sys
sys.stdout.reconfigure(encoding='utf-8')
W = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets'
P = 'problems/signed-difference-sets/lean/'
exec(open('imported.py', encoding='utf-8').read().split('C = list')[0].split('CL = ')[0])
cl = closure('b6867622')
T = {r['key']: r for r in csv.DictReader(open('cases.tsv', encoding='utf-8', newline=''), delimiter='\t')}
for l in open('targets.txt', encoding='utf-8'):
    key, thm, d, src = l.strip().split('|')
    if d != '2026-11-19' or not src.startswith('Johnson'): continue
    g = subprocess.run(['git', '-C', W, 'grep', '-l', 'theorem ' + thm.split('.')[-1], 'b6867622', '--', P], capture_output=True).stdout.decode().split()
    ns = '.'.join(thm.split('.')[:-1])
    f = next((x.split(':', 1)[1] for x in g if ('namespace ' + ns) in show('b6867622', x.split(':', 1)[1])), None)
    mod = f[len(P):-5].replace('/', '.')
    if mod not in cl: continue
    old = show('b6867622', f); new = show('c4440e23', f)
    m = re.search(r'theorem ' + re.escape(thm.split('.')[-1]) + r'[^:]*:([^\n]*)', old)
    print(key, thm, '| same file at baseline:', old == new, '| stmt:', m[1].strip()[:70], '| census:', T[key]['first_public'], T[key]['first_public_date'], T[key]['claims'][:80])
