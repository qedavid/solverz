import csv, json, re, collections, sys
sys.stdout.reconfigure(encoding="utf-8")
idx = json.load(open('idx.json', encoding='utf-8'))
rows = list(csv.DictReader(open(r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked/cases.csv', encoding='utf-8', newline='')))
missing = []; dup = []
forms = collections.defaultdict(list)
for r in rows:
    t = r['lean_theorem']
    if t not in idx: missing.append(t); continue
    if len(idx[t]) > 1: dup.append(t)
    f, ln, st = idx[t][0]
    st = re.sub(r'\s+', ' ', st)
    norm = re.sub(r'\d+', 'N', st.split(' ', 2)[2] if st.count(' ') >= 2 else st)
    forms[norm].append((r, f, ln, st))
print('missing', len(missing), missing[:10])
print('dup', len(set(dup)), list(set(dup))[:5])
print('forms', len(forms))
for k, v in sorted(forms.items(), key=lambda x: -len(x[1])):
    print(len(v), '|', k[:260])
