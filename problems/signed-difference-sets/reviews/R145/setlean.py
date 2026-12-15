"""Compare each set file with the set in its theorem's Lean file (mask decoding written from Index.lean)."""
import csv, json, re, sys, collections
sys.stdout.reconfigure(encoding="utf-8")
U = r'F:/WIN_DATA/Documents/Coding/sds-data-v1.0/unpacked'
idx = json.load(open('idx.json', encoding='utf-8'))
sets = json.load(open('sets.json'))
rows = list(csv.DictReader(open(U + '/cases.csv', encoding='utf-8', newline='')))
kinds = collections.Counter(); other = []; bad = []
for r in rows:
    if not r['set_file']: continue
    t = r['lean_theorem']; f, ln, st = idx[t][0]
    ns = t.rsplit('.', 1)[0]
    s = open(U + '/' + f, encoding='utf-8').read()
    m = re.search(r'^namespace ' + re.escape(ns) + r'\s*$(.*?)^end ' + re.escape(ns) + r'\s*$', s, re.M | re.S)
    blk = m[1] if m else s
    P = re.search(r'^def plus : ℕ :=\s*(0x[0-9a-f]+)\s*$', blk, re.M)
    N = re.search(r'^def minus : ℕ :=\s*(0x[0-9a-f]+)\s*$', blk, re.M)
    S = re.search(r'^def sds\s*:\s*(.*?)\s*→ SignType :=\s*fun x => ofMasks plus minus \(Indexed\.equiv x\)', blk, re.M | re.S)
    if not (P and N and S):
        kinds['other'] += 1; other.append((r['set_file'], f, t)); continue
    G = re.sub(r'\s+', ' ', S[1]).strip()
    ms = [int(x) for x in re.findall(r'ZMod (\d+)', G)]
    if G != ' × '.join('ZMod %d' % m for m in ms): bad.append((r['set_file'], 'type ' + G)); continue
    # theorem's group must be the same type string
    if 'HasSDS (' + G + ')' not in re.sub(r'\s+', ' ', st): bad.append((r['set_file'], 'thm group differs from sds type'))
    p, n = int(P[1], 16), int(N[1], 16)
    size = 1
    for m_ in ms: size *= m_
    D = {}
    for i in range(size):
        sgn = 1 if (p >> i) & 1 else (-1 if (n >> i) & 1 else 0)
        if sgn:
            c = []; j = i
            for m_ in reversed(ms): c.append(j % m_); j //= m_
            D[tuple(reversed(c))] = sgn
    sms, sk, slam, sD = sets[r['set_file'].split('/')[-1]]
    sD = {tuple(c): s for c, s in sD}
    kinds['mask'] += 1
    if sms != ms: bad.append((r['set_file'], 'factor order %s vs %s' % (sms, ms))); continue
    if D != sD: bad.append((r['set_file'], 'set differs', len(D), len(sD)))
    if (p >> size) or (n >> size): kinds['bits beyond size'] += 1
    if p & n: kinds['overlapping bits'] += 1
print(dict(kinds)); print('bad', bad[:20])
for o in other[:30]: print('OTHER', o)
