"""Print the statement (up to ':=') of Lean declarations by (possibly qualified) name. Read-only."""
import sys, os, re
ROOT = sys.argv[1]
names = sys.argv[2:]
files = []
for dp, dn, fn in os.walk(ROOT):
    for f in fn:
        if f.endswith('.lean'): files.append(os.path.join(dp, f))
texts = {f: open(f, encoding='utf-8').read().split('\n') for f in files}
for name in names:
    last = name.split('.')[-1]
    quals = name.split('.')[:-1]
    pat = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|public\s+)?(?:theorem|lemma|def|abbrev)\s+([\w.\']*\.)?' + re.escape(last) + r'(\s|$)')
    hits = []
    for f, lines in texts.items():
        for i, l in enumerate(lines):
            m = pat.match(l)
            if not m: continue
            # namespace context
            ns = []
            for l2 in lines[:i]:
                mm = re.match(r'^\s*namespace\s+([\w.]+)', l2)
                if mm: ns.append(mm.group(1))
                mm = re.match(r'^\s*end\s+([\w.]+)\s*$', l2)
                if mm and ns and ns[-1] == mm.group(1): ns.pop()
            full = '.'.join(ns) + '.' + (m.group(1) or '') + last
            hits.append((f, i, full))
    good = [h for h in hits if h[2].endswith('.'.join(quals + [last]))] or hits
    print('=' * 100); print('NAME', name, ' hits:', len(hits), ' matching:', len(good))
    for f, i, full in good[:2]:
        lines = texts[f]; out = []
        j = i
        while j < len(lines):
            out.append(lines[j])
            if ':=' in lines[j] or (j > i and lines[j].strip() == ''): break
            j += 1
        k = i - 1; doc = []
        if k >= 0 and lines[k].strip().endswith('-/'):
            while k >= 0:
                doc.insert(0, lines[k])
                if '/--' in lines[k]: break
                k -= 1
        print('--', os.path.relpath(f, ROOT), 'line', i + 1, ':', full)
        print('\n'.join(doc[-25:])); print('\n'.join(out[:60]))
