"""Appendix D names: is each one's last component declared in lean/ at the tag p2-baseline-7 (git grep), and at HEAD's working tree?"""
import re, subprocess, os
BS = chr(92)
tex = open('papers/P2/sections/appendix.tex', encoding='utf-8').read()
names = set()
for m in re.finditer(re.escape(BS + 'lean{') + r'([^}]*)\}', tex):
    n = m.group(1).replace(BS + 'allowbreak', '').replace(BS + '_', '_').replace(' ', '')
    names.add(n)
TAG = 'signed-difference-sets/p2-baseline-7'
def declared(last, ref):
    pat = r'(theorem|lemma|def|abbrev|instance|structure)\s+(\S*\.)?' + re.escape(last) + r'(\s|$|:|\()'
    args = ['git', 'grep', '-l', '-E', pat]
    if ref: args.append(ref)
    args += ['--', 'lean/']
    r = subprocess.run(args, capture_output=True, text=True, encoding='utf-8')
    return bool(r.stdout.strip())
missing_tag = []
for n in sorted(names):
    last = n.split('.')[-1]
    if not re.fullmatch(r"[A-Za-z0-9_'!?]+", last): continue
    if not declared(last, TAG):
        missing_tag.append((n, declared(last, None)))
print('names', len(names), 'not declared at the tag', len(missing_tag))
for n, head in missing_tag: print(n, '| in working tree:', head)
