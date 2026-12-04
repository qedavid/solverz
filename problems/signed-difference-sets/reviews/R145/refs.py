import re, sys
sys.stdout.reconfigure(encoding='utf-8')
md = open(r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/upload/README.md', encoding='utf-8').read()
bib = open('p2/refs.bib', encoding='utf-8').read()
entries = {}
for m in re.finditer(r'@\w+\{([^,]+),(.*?)\n\}', bib, re.S):
    f = dict((k.lower(), re.sub(r'\s+', ' ', v).strip()) for k, v in re.findall(r'(\w+)\s*=\s*\{((?:[^{}]|\{[^{}]*\})*)\}', m[2]))
    entries[m[1]] = f
bydoi = {e.get('doi', '').lower(): k for k, e in entries.items() if e.get('doi')}
refs = md[md.find('## References'):md.find('## Licences')]
for line in re.split(r'\n- ', refs):
    line = re.sub(r'\s+', ' ', line)
    d = re.search(r'doi:(\S+?)\.?(?:\s|$)', line)
    if not d: print('NO DOI:', line[:90]); continue
    doi = d[1].rstrip('.').lower()
    k = bydoi.get(doi)
    if not k: print('DOI not in refs.bib:', doi, '|', line[:80]); continue
    e = entries[k]
    probs = []
    for fld in ('year', 'volume', 'pages'):
        v = e.get(fld)
        if v:
            v2 = v.replace('--', '–')
            if v2 not in line: probs.append((fld, v))
    if probs: print('MISMATCH', k, probs, '|', line[:110])
