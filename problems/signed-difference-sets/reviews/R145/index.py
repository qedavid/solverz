"""Index theorem statements of the shipped Lean library: full name -> (file, line, statement text)."""
import os, re, sys, json
ROOT = sys.argv[1]
decl = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+)?(theorem|lemma|def|abbrev|instance)\s+([^\s:({\[]+)')
out = {}
for dp, dn, fn in os.walk(ROOT):
    for f in fn:
        if not f.endswith('.lean'): continue
        p = os.path.join(dp, f)
        lines = open(p, encoding='utf-8').read().split('\n')
        ns = []  # stack of (kind, name parts)
        i = 0
        incomment = 0
        while i < len(lines):
            L = lines[i]
            s = L.strip()
            # crude block comment tracking
            if incomment:
                incomment += s.count('/-') - s.count('-/')
                i += 1; continue
            if s.startswith('/-'):
                incomment = s.count('/-') - s.count('-/')
                if incomment < 0: incomment = 0
                i += 1; continue
            m = re.match(r'^namespace\s+(\S+)', s)
            if m: ns.append(('ns', m.group(1).split('.'))); i += 1; continue
            m = re.match(r'^(?:noncomputable\s+|public\s+|@\[[^\]]*\]\s*)*section\b\s*(\S*)', s)
            if m and s.split()[0] in ('section','public','noncomputable','@[expose]'): 
                if 'section' in s.split()[:3]:
                    ns.append(('sec', [m.group(1)] if m.group(1) else [])); i += 1; continue
            m = re.match(r'^end\b\s*(\S*)', s)
            if m and ns: ns.pop(); i += 1; continue
            m = decl.match(s)
            if m and m.group(1) in ('theorem', 'lemma'):
                name = m.group(2)
                prefix = [x for k, parts in ns if k == 'ns' for x in parts]
                full = '.'.join(prefix + [name]) if not name.startswith('_root_.') else name[7:]
                # statement until ':=' at depth 0 or ' := by'
                txt = []
                j = i
                while j < len(lines):
                    txt.append(lines[j])
                    if ':=' in lines[j]: break
                    j += 1
                stmt = ' '.join(t.strip() for t in txt)
                stmt = stmt[:stmt.find(':=')] if ':=' in stmt else stmt
                out.setdefault(full, []).append((os.path.relpath(p, ROOT).replace(os.sep, "/"), i+1, stmt))
                i = j + 1; continue
            i += 1
json.dump(out, open(sys.argv[2], 'w', encoding='utf-8'))
print(len(out))
