"""Every name in scratch/unbuilt/AxBuilt.lean must be a real declaration; which row theorems it covers; sorry/axiom/native_decide scan."""
import re, os, glob
ROOT = os.path.join(os.path.dirname(__file__), '..', '..', '..')
L = os.path.join(ROOT, 'lean', 'SignedDifferenceSets')
ax = open(os.path.join(ROOT, 'scratch', 'unbuilt', 'AxBuilt.lean'), encoding='utf-8').read()
names = re.findall(r'`(SignedDifferenceSets\.[\w.\'_]+)', ax)
files = [os.path.join(L, x) for x in ['IndexQ.lean', 'IndexQSign.lean', 'IndexQSplit.lean', 'OneZero.lean', 'Complement.lean']]
files += glob.glob(os.path.join(L, 'IndexQRows', '*.lean')) + glob.glob(os.path.join(L, 'IndexQSignRows', '*.lean')) + glob.glob(os.path.join(L, 'OneZeroRows', '*.lean'))
decls = set()
for f in files:
    ns = []
    for ln in open(f, encoding='utf-8'):
        m = re.match(r'namespace\s+(\S+)', ln)
        if m: ns.append(m[1]); continue
        m = re.match(r'end\s+(\S+)', ln)
        if m and ns and ns[-1] == m[1]: ns.pop(); continue
        m = re.match(r'(?:private\s+|protected\s+|noncomputable\s+)*(theorem|def|lemma|abbrev)\s+(\S+)', ln)
        if m:
            nm = m[2]
            full = nm[len('_root_.'):] if nm.startswith('_root_.') else '.'.join(ns + [nm])
            decls.add(full)
missing = [n for n in names if n not in decls]
print('names', len(names), 'missing (no such declaration in these files):', missing)
rowthms = {d for d in decls if re.search(r'\.n\d+_not_hasSDS$', d)}
checked = set(names)
print('row theorems', len(rowthms), 'not axiom-checked:', sorted(rowthms - checked, key=lambda s: int(re.search(r'n(\d+)_', s)[1])))
for f in files:
    t = open(f, encoding='utf-8').read()
    for bad in ['sorry', 'native_decide', 'axiom ', 'admit', 'implemented_by', 'extern', 'unsafe']:
        if bad in t: print('TOKEN', bad, 'in', os.path.relpath(f, L))
