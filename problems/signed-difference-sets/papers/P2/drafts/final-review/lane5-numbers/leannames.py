"""Lane 5: check that every Lean name printed in the paper (\\lean{...} in the .tex sources, and Lean names in the PDF
text) is declared in lean/SignedDifferenceSets/ and imported by the library root.

Usage: python leannames.py <problem folder> <pdf text>
Writes lane5-numbers/decls.tsv (name, file) for later lookups.
"""
import os, re, sys, collections

PROB = sys.argv[1]
LEAN = os.path.join(PROB, 'lean')
SRC = os.path.join(PROB, 'papers', 'P2')
HERE = os.path.dirname(os.path.abspath(__file__))

DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|public|noncomputable|nonrec|partial|unsafe|meta)\s+)*'
                  r'(theorem|lemma|def|abbrev|instance|structure|inductive|class|opaque|axiom)\s+([^\s:({\[]+)')
NS = re.compile(r'^\s*namespace\s+(\S+)')
END = re.compile(r'^\s*end(?:\s+(\S+))?\s*$')
SEC = re.compile(r'^\s*(?:public\s+)?(?:noncomputable\s+)?section(?:\s+(\S+))?\s*$')


def strip_comments(text):
    text = re.sub(r'/-.*?-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


decls = {}
for dp, dn, fn in os.walk(LEAN):
    for f in fn:
        if not f.endswith('.lean'):
            continue
        p = os.path.join(dp, f)
        stack = []
        for line in strip_comments(open(p, encoding='utf-8').read()).splitlines():
            m = NS.match(line)
            if m:
                stack.append(('ns', m.group(1)))
                continue
            m = SEC.match(line)
            if m:
                stack.append(('sec', m.group(1) or ''))
                continue
            m = END.match(line)
            if m and stack:
                stack.pop()
                continue
            m = DECL.match(line)
            if m:
                name = m.group(2)
                if name.startswith('_root_.'):
                    full = name[7:]
                else:
                    pre = '.'.join(s[1] for s in stack if s[0] == 'ns')
                    full = (pre + '.' + name) if pre else name
                decls.setdefault(full, os.path.relpath(p, LEAN))
with open(os.path.join(HERE, 'decls.tsv'), 'w', encoding='utf-8') as o:
    for k, v in sorted(decls.items()):
        o.write(f'{k}\t{v}\n')

# names printed: \lean{...} in the sources
names = collections.OrderedDict()
for d in ('sections', 'figures'):
    for f in sorted(os.listdir(os.path.join(SRC, d))):
        if f.endswith('.tex'):
            t = open(os.path.join(SRC, d, f), encoding='utf-8').read()
            for m in re.finditer(r'\\lean\{((?:[^{}]|\{[^{}]*\})*)\}', t):
                n = m.group(1).replace('\\allowbreak', '').replace('\\_', '_').replace(' ', '').replace('{}', '')
                names.setdefault(n, f)


# root closure: modules imported by the root, transitively
def imports_of(mod):
    p = os.path.join(LEAN, *mod.split('.')) + '.lean'
    if not os.path.exists(p):
        return None
    return re.findall(r'^(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)', open(p, encoding='utf-8').read(), flags=re.M)


closure, todo = set(), ['SignedDifferenceSets']
while todo:
    m = todo.pop()
    if m in closure or not m.startswith('SignedDifferenceSets'):
        continue
    closure.add(m)
    todo += imports_of(m) or []

miss, outside = [], []
for n, f in names.items():
    if n in ('SignedDifferenceSets', 'General', 'General.'):
        continue
    cands = [n, 'SignedDifferenceSets.' + n]
    hit = next((c for c in cands if c in decls), None)
    if hit is None:
        miss.append((n, f))
        continue
    mod = decls[hit][:-5].replace(os.sep, '.')
    if mod not in closure:
        outside.append((n, decls[hit]))
print('names printed via \\lean{}:', len(names), '; declarations parsed:', len(decls), '; root closure modules:', len(closure))
print('NOT FOUND:', len(miss))
for x in miss:
    print('  ', x)
print('FOUND BUT OUTSIDE THE ROOT CLOSURE:', len(outside))
for x in outside:
    print('  ', x)
