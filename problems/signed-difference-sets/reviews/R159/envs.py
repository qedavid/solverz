"""R159: compare every theorem-like environment (with its optional argument and label) in papers/P2/sections/*.tex
between two commits; prints the environments that differ, appear or disappear."""
import subprocess, re, sys
KINDS = 'theorem|proposition|lemma|corollary|result|definition|example|remark|conjecture|problem|proof'
ENV = re.compile(r'\\begin\{(' + KINDS + r')\}(.*?)\\end\{\1\}', re.S)
def envs(rev):
    files = subprocess.run(['git', 'ls-tree', '--name-only', rev, 'problems/signed-difference-sets/papers/P2/sections/'],
                           capture_output=True, text=True).stdout.split()
    out = {}
    for f in files:
        t = subprocess.run(['git', 'show', f'{rev}:{f}'], capture_output=True, text=True, encoding='utf-8').stdout
        for i, m in enumerate(ENV.finditer(t)):
            out[(f.split('/')[-1], m.group(1), i)] = ' '.join(m.group(2).split())
    return out
a, b = envs(sys.argv[1]), envs(sys.argv[2])
print('environments', len(a), len(b))
for k in sorted(set(a) | set(b)):
    if a.get(k) != b.get(k):
        print('DIFF', k, (a.get(k) or '')[:120], '=>', (b.get(k) or '')[:120])
