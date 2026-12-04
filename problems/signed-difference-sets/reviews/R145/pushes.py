"""Upper-bound check of first_public dates: is the row's Lean theorem already in an earlier push?"""
import csv, json, re, subprocess, sys, collections
sys.stdout.reconfigure(encoding='utf-8')
W = r'F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets'
LEAN = 'problems/signed-difference-sets/lean/'
# last push of each date (origin/main reflog) and the solve-branch push
PUSHES = [('2026-11-05', '90e8e9cf'), ('2026-11-06', 'd7df481c'), ('2026-11-07', '63dc7a96'), ('2026-11-09', '9dcc5b33'),
          ('2026-11-16', '56d27302'), ('2026-11-19', 'b6867622'), ('2026-11-30', '3a39ca8c'), ('2026-12-04', 'ef1a05f5')]
def decls(commit):
    out = subprocess.run(['git', '-C', W, 'grep', '-n', '-E', r'^(namespace|end|theorem) ', commit, '--', LEAN],
                         capture_output=True).stdout.decode('utf-8', 'replace').split('\n')
    have = set(); ns = collections.defaultdict(list)
    for l in out:
        if not l: continue
        _, path, _, txt = l.split(':', 3)
        f = path[len(LEAN):]
        w = txt.split()
        if w[0] == 'namespace': ns[f].append(w[1])
        elif w[0] == 'end':
            if ns[f]: ns[f].pop()
        else:
            name = re.match(r"theorem ([^\s:({\[]+)", txt)
            if name: have.add('.'.join(ns[f] + [name[1]]))
    return have
C = list(csv.DictReader(open(r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked/cases.csv', encoding='utf-8', newline='')))
H = {d: decls(c) for d, c in PUSHES}
print({d: len(h) for d, h in H.items()})
bad = collections.Counter(); ex = []
for r in C:
    t = r['lean_theorem']
    first = next((d for d, _ in PUSHES if t in H[d]), None)
    fp, fd = r['first_public'], r['first_public_date']
    if fp.startswith('Schneider') or fp == 'this dataset':
        key = (fd, first)
        bad[key] += 1
        if first and first < fd and len(ex) < 12: ex.append((r['gordon_key'] or r['set_file'], t, fd, first))
for k, n in sorted(bad.items(), key=str): print(k, n)
for e in ex: print('EARLIER', e)
print('--- other sources: our Lean theorem already pushed before their date?')
cnt = collections.Counter(); exs = []
for r in C:
    fp, fd = r['first_public'], r['first_public_date']
    if fp.startswith('Schneider') or fp == 'this dataset': continue
    first = next((d for d, _ in PUSHES if r['lean_theorem'] in H[d]), None)
    if first and first < fd:
        cnt[(fp[:30], fd, first)] += 1
        if len(exs) < 6: exs.append((r['gordon_key'], r['lean_theorem'], fp[:30], fd, first))
for k, n in sorted(cnt.items()): print(n, k)
for e in exs: print(e)
with open('targets.txt', 'w', encoding='utf-8') as fh:
    for r in C:
        fp, fd = r['first_public'], r['first_public_date']
        first = next((d for d, _ in PUSHES if r['lean_theorem'] in H[d]), None)
        if first and first < fd and first in ('2026-11-07', '2026-11-19'):
            fh.write('|'.join([r['gordon_key'], r['lean_theorem'], first, fp[:20]]) + chr(10))
