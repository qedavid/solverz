"""R159: is Section 10.6 word for word unchanged apart from headings and \\FloatBarrier? Compares the text from
\\subsection{Gordon's other tables} to the end of census.tex at two commits."""
import subprocess, re, difflib, sys
P = 'problems/signed-difference-sets/papers/P2/sections/census.tex'
def sec(rev):
    t = subprocess.run(['git', 'show', f'{rev}:{P}'], capture_output=True, text=True, encoding='utf-8').stdout
    s = t[t.index(r"\subsection{Gordon's other tables}"):]
    heads = re.findall(r'\\paragraph\{[^}]*\}', s)
    s = re.sub(r'\\paragraph\{[^}]*\}', ' ', s).replace(r'\FloatBarrier', ' ')
    return s.split(), heads
a, ha = sec(sys.argv[1]); b, hb = sec(sys.argv[2])
print('headings before', ha, 'after', hb)
for op in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
    if op[0] != 'equal':
        print(op[0], ' '.join(a[op[1]:op[2]]), '=>', ' '.join(b[op[3]:op[4]]))
