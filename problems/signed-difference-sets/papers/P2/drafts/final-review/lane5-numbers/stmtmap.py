"""Lane 5: map each numbered statement (number, kind, label) to its Appendix D Lean names, and print the Lean
signature of a chosen statement's theorems for comparison with the printed statement.

Usage: python stmtmap.py <problem folder> [number ...]      e.g.  python stmtmap.py . 4.22 A.2
Without numbers: checks that every numbered statement except Examples/Definitions/Remarks has an Appendix D row,
and that no row points to a missing label.
"""
import os, re, sys

PROB = sys.argv[1]
SRC = os.path.join(PROB, 'papers', 'P2')
HERE = os.path.dirname(os.path.abspath(__file__))
ORDER = ['introduction', 'preliminaries', 'counting', 'characters', 'primeonce', 'fielddescent', 'multipliers',
         'lines', 'constructions', 'census', 'method', 'problems', 'technical', 'searches', 'tables', 'appendix']
ENV = re.compile(r'\\begin\{(theorem|proposition|lemma|corollary|result|definition|example|remark|'
                 r'theoremd|propositiond|lemmad|corollaryd|resultd)\}|\\(section|subsection)\*?\{|\\appendix')
sec, app, num = 0, False, 0
label_num, num_kind = {}, {}
for f in ORDER:
    t = open(os.path.join(SRC, 'sections', f + '.tex'), encoding='utf-8').read()
    t = re.sub(r'(?<!\\)%[^\n]*', '', t)
    if f == 'technical':
        app, sec = True, 0
    for m in ENV.finditer(t):
        if m.group(2) == 'section':
            sec += 1; num = 0
            continue
        if m.group(2) == 'subsection' or m.group(0) == '\\appendix':
            continue
        num += 1
        n = ('ABCD'[sec - 1] if app else str(sec)) + '.' + str(num)
        lab = re.match(r'(?:\[[^\]]*(?:\[[^\]]*\][^\]]*)*\])?\s*\\label\{([^}]*)\}', t[m.end():m.end() + 600], re.S)
        if not lab:
            lab = re.search(r'\\label\{([^}]*)\}', t[m.end():m.end() + 400])
        kind = m.group(1)
        num_kind[n] = kind
        if lab:
            label_num[lab.group(1)] = n

# Appendix D rows
rows = {}
app_t = open(os.path.join(SRC, 'sections', 'appendix.tex'), encoding='utf-8').read()
for line in app_t.splitlines():
    m = re.match(r'^(?:[A-Za-z.]+~)\\ref\{([^}]*)\}\s*&\s*(.*)\\\\\s*$', line)
    if m:
        names = [x.replace('\\allowbreak', '').replace('\\_', '_').replace(' ', '')
                 for x in re.findall(r'\\lean\{((?:[^{}]|\{[^{}]*\})*)\}', m.group(2))]
        rows[m.group(1)] = (names, re.sub(r'\\lean\{((?:[^{}]|\{[^{}]*\})*)\}', 'L', m.group(2)))

decls = dict(l.rstrip('\n').split('\t') for l in open(os.path.join(HERE, 'decls.tsv'), encoding='utf-8'))


def signature(name):
    full = name if name in decls else 'SignedDifferenceSets.' + name
    p = os.path.join(PROB, 'lean', decls[full])
    t = open(p, encoding='utf-8').read()
    short = full.split('.')[-1]
    for m in re.finditer(r'(theorem|lemma|def)\s+(\S+)', t):
        if m.group(2).split('.')[-1] == short and full.endswith(m.group(2).lstrip('_root_.')):
            end = t.find(':=', m.end())
            return decls[full] + '\n' + t[m.start():end].strip()
    return decls[full] + ' (signature not extracted)'


if len(sys.argv) > 2:
    inv = {v: k for k, v in label_num.items()}
    for n in sys.argv[2:]:
        lab = inv.get(n)
        print('=' * 100)
        print(n, num_kind.get(n), lab, '| row text:', rows.get(lab, ([], 'NO ROW'))[1][:300])
        for name in rows.get(lab, ([], ''))[0]:
            try:
                print('--', name, '::', signature(name))
            except KeyError:
                print('--', name, ':: NOT FOUND')
else:
    print('statements', len(num_kind), 'labelled', len(label_num), 'rows', len(rows))
    for lab in rows:
        if lab not in label_num:
            print('ROW WITH UNKNOWN LABEL', lab)
    for lab, n in sorted(label_num.items(), key=lambda x: x[1]):
        k = num_kind[n]
        if k not in ('definition', 'remark') and lab not in rows:
            print('NO ROW', n, k, lab)
