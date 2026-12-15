import re, glob, sys, os
B = chr(92)
d = sys.argv[1]
kinds = 'theorem|lemma|proposition|corollary|result|theoremd|propositiond|lemmad|corollaryd|resultd'
pat = re.compile(re.escape(B + 'begin{') + '(' + kinds + ')' + re.escape('}') + '(.{0,300}?)' + re.escape(B + 'label{') + '([^}]+)' + re.escape('}'), re.S)
envs = {}
for f in glob.glob(d + '/*.tex'):
    if f.endswith('appendix.tex'): continue
    t = open(f, encoding='utf-8').read()
    for m in pat.finditer(t):
        envs[m.group(3)] = (m.group(1), os.path.basename(f))
app = open(d + '/appendix.tex', encoding='utf-8').read()
missing = [(l, e) for l, e in envs.items() if (B + 'ref{' + l + '}') not in app]
print(len(envs), 'statements; not in Appendix D:', missing)
print('daggered:', [l for l, e in envs.items() if e[0].endswith('d')])
