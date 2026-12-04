"""Check every cases.csv row against the shipped Lean statement of its theorem (own code)."""
import csv, json, re, sys, collections, os
sys.stdout.reconfigure(encoding="utf-8")
U = r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked'
idx = json.load(open('idx.json', encoding='utf-8'))
rows = list(csv.DictReader(open(U + '/cases.csv', encoding='utf-8', newline='')))

def factor(n):
    f = collections.Counter(); d = 2
    while d * d <= n:
        while n % d == 0: f[d] += 1; n //= d
        d += 1
    if n > 1: f[n] += 1
    return f
def inv(ms):
    """invariant-factor signature: sorted prime-power multiset"""
    out = []
    for m in ms:
        if m < 1: return None
        for p, e in factor(m).items(): out.append(p ** e)
    return tuple(sorted(out))

errs = []
def err(r, msg): errs.append((r['gordon_key'] or r['set_file'], r['lean_theorem'], msg))

# csv self-consistency
KEY = re.compile(r'SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)$')
for r in rows:
    v, k, lam, n = int(r['v']), int(r['k']), int(r['lambda']), int(r['n'])
    gms = [int(x[1:]) for x in r['group'].split(' x ')]
    if n != k - lam: err(r, 'n != k-lam')
    prod = 1
    for m in gms: prod *= m
    if prod != v: err(r, 'v != |group|')
    if r['gordon_key']:
        m = KEY.match(r['gordon_key'])
        if not m: err(r, 'bad key'); continue
        if (int(m[1]), int(m[2]), int(m[3])) != (v, k, lam): err(r, 'key params')
        if [int(x) for x in m[4].split(',')] != gms: err(r, 'key group != group col')
    if r['answer'] not in ('none', 'exists'): err(r, 'answer')

# list bodies
src_cache = {}
def src(f):
    if f not in src_cache: src_cache[f] = open(os.path.join(U, f), encoding='utf-8').read()
    return src_cache[f]
ROWLIT = re.compile(r'⟨\s*(\d+)\s*,\s*\[([\d,\s]*)\]\s*,\s*(\d+)\s*,\s*\(?(-?\d+)\)?\s*⟩')
def list_rows(thm_file, name):
    # find "def name" in files of the same directory (or same file)
    cands = [thm_file] + [os.path.join(os.path.dirname(thm_file), x).replace(os.sep, '/') for x in os.listdir(os.path.join(U, os.path.dirname(thm_file))) if x.endswith('.lean')]
    for f in cands:
        s = src(f)
        m = re.search(r'^def ' + re.escape(name) + r'\b[^\n]*:= \[', s, re.M)
        if m:
            i = m.end() - 1; depth = 0
            for j in range(i, len(s)):
                if s[j] == '[': depth += 1
                elif s[j] == ']':
                    depth -= 1
                    if depth == 0: break
            body = s[i:j + 1]
            ent = ROWLIT.findall(body) if 'List Row' in s[m.start():m.end()] else re.findall(r'\(\s*' + ROWLIT.pattern + r'\s*,', body)
            return f, [(int(a), [int(x) for x in b.replace(' ', '').split(',') if x], int(c), int(d)) for a, b, c, d in ent], body
    return None, None, None

forms = collections.Counter(); checked = 0; listuse = collections.defaultdict(list)
for r in rows:
    t = r['lean_theorem']; f, ln, st = idx[t][0]
    st = re.sub(r'\s+', ' ', st)
    k, lam = int(r['k']), int(r['lambda'])
    want = inv([int(x[1:]) for x in r['group'].split(' x ')])
    neg = '¬' in st
    if neg != (r['answer'] == 'none'): err(r, 'negation mismatch: ' + st)
    m = re.search(r'x ∈ (\w+)\)', st)
    if m:
        forms['list'] += 1
        lf, ents, body = list_rows(f, m[1])
        if ents is None: err(r, 'list not found ' + m[1]); continue
        listuse[(lf, m[1])].append(r)
        hit = [e for e in ents if inv(e[1]) == want and e[2] == k and e[3] == lam]
        if not hit: err(r, 'row not in list %s:%s' % (lf, m[1]))
        if not re.search(r'¬ @HasSDS \(Grp x(\.1)?\.ms\) _ inst x(\.1)?\.k x(\.1)?\.lam\s*$', st.strip()): err(r, 'list form ' + st)
        checked += 1; continue
    m = re.search(r'(¬ )?@?HasSDS \((Grp \[[\d, ]+\]|ZMod \d+(?: × ZMod \d+)*)\)(?: _ inst)? (\d+) \(?(-?\d+)(?: : ℤ)?\)?\s*$', st.strip())
    if not m: err(r, 'unparsed ' + st); continue
    g = m[2]
    ms = [int(x) for x in re.findall(r'\d+', g)]
    forms['single:' + ('Grp' if g.startswith('Grp') else 'ZMod')] += 1
    if inv(ms) != want: err(r, 'group %s vs %s' % (g, r['group']))
    if g.startswith('ZMod') and ms != [int(x[1:]) for x in r['group'].split(' x ')]: forms['single-order-differs'] += 1
    if int(m[3]) != k or int(m[4]) != lam: err(r, 'k/lam %s %s vs %d %d' % (m[3], m[4], k, lam))
    if st.count('HasSDS') != 1: err(r, 'multiple HasSDS ' + st)
    checked += 1
print('checked', checked, dict(forms))
print('errors', len(errs))
for e in errs[:40]: print(e)
# lists: entries not cited by csv and duplicates
for (lf, name), rs in sorted(listuse.items()):
    _, ents, _ = list_rows(lf, name)
    print(lf, name, 'entries', len(ents), 'csv rows', len(rs))
json.dump(errs, open('stmt_errs.json', 'w'), ensure_ascii=False)
