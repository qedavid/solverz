# collect2.py: merges every run into ../results.tsv and ../sets.tsv and prints the tallies. Sets are re-checked by
# check_set.py (plain Python, no shared code). A row with contradictory verdicts is reported and left out.
import json, glob, os, re, collections, math, csv
from check_set import check
import join as J
HERE = os.path.dirname(os.path.abspath(__file__))
SC = os.path.join(HERE, '..', '..', '..')
TAB = chr(9)
A1 = 'join.py (kernel3) with its list builders replaced by spectral lists; normal forms from Tan Thm 3.4, contraction from C10'
A2 = 'join.py (kernel3) on lists of all solutions of |psi(X)|^2 = n (no multiplier theorem); contraction from C10'
A3 = 'full spectral decision: every character value from the complete solution lists, Fourier inversion with integrality at every quotient; no multiplier theorem, no join engine'
SRC = [  # (glob, idea label, how)
    ('p[123456]_*.jsonl', 'A1 spectral lists + join', A1),
    ('out_*.jsonl', 'A2 full-solver lists + join', A2),
    ('out2_*.jsonl', 'A2 full-solver lists + join', A2),
    ('cyc_[0-9].jsonl', 'A3 full spectral decision', A3 + ' (cyc.py)'),
    ('cyc2_[0-9].jsonl', 'A3 full spectral decision', A3 + ' (cyc2.py)'),
    ('cyc3_[0-9].jsonl', 'A3 full spectral decision', A3 + ' (cyc2.py)'),
    ('cyc4_[0-9].jsonl', 'A3 full spectral decision', A3 + ' (nc6.py)'),
    ('cyc5_[0-9].jsonl', 'A3 full spectral decision', A3 + ' (nc6.py)'),
    ('cycg_[0-9].jsonl', 'A3 full spectral decision', A3 + ' (cyc2.py, gcd(v, n) = 1)'),
    ('nc_[0-9].jsonl', 'A3 full spectral decision', A3 + ' (nc.py: any abelian group, tests at every subgroup of the dual)'),
    ('nc2_[0-9].jsonl', 'A3 full spectral decision', A3 + ' (nc.py: any abelian group, tests at every subgroup of the dual)'),
    ('ncr_[0-9].jsonl', 'A3 full spectral decision', A3 + ' (ncr.py: the same search with the candidates in random order)'),
    ('nc4_[0-9].jsonl', 'A3 full spectral decision', A3 + ' (nc6.py: any abelian group, tests at every subgroup of the dual)'),
    ('nc3_[0-9].jsonl', 'A3 full spectral decision', A3 + ' (nc6.py: any abelian group, tests at every subgroup of the dual)'),
]
cls_of = dict(l.split() for l in open(os.path.join(SC, 'ideator', 'none', 'core_class.tsv'), encoding='utf-8') if l.strip())
prior = {r['id']: r['status'] for r in csv.DictReader(open(os.path.join(SC, 'library', 'coverage', 'join', 'results.tsv'), encoding='utf-8'), delimiter=TAB)}
def domain(key):
    inv, k, lam = J.parse_key(key); n = k - lam; v = math.prod(inv)
    cyc = 'cyclic' if len(inv) == 1 else 'non-cyclic'
    if math.gcd(v, n) == 1: return 'gcd 1, ' + cyc
    P = [p for p in J.prime_factors(v) if n % p == 0]
    nU = math.prod(J.part(a, P) for a in inv)
    return ('V trivial, ' if nU == v else 'gcd > 1, ') + cyc
rec = collections.defaultdict(list)
for pat, idea, how in SRC:
    for fn in sorted(glob.glob(os.path.join(HERE, pat))):
        for l in open(fn):
            try: d = json.loads(l)
            except Exception: continue
            d['_idea'], d['_how'], d['_file'] = idea, how, os.path.basename(fn)
            rec[d['id']].append(d)
# A4: a character order m | exp G for which alpha conj(alpha) = n has no solution at all (scan_single.tsv)
keys = dict(l.rstrip(chr(10)).split(TAB)[:2] for l in open(os.path.join(HERE, 'open_rows.tsv'), encoding='utf-8') if l.strip())
for scan in (os.path.join(HERE, 'scan_single.tsv'), os.path.join(HERE, 'scan2.tsv')):
    if not os.path.exists(scan): continue
    for l in open(scan, encoding='utf-8'):
        p = l.rstrip(chr(10)).split(TAB)
        if len(p) < 7 or p[2] != '0': continue
        for rid in p[6].split(','):
            rec[rid].append(dict(id=rid, key=keys[rid], status='none', reason='no alpha in Z[zeta_%s] with |alpha|^2 = %s' % (p[0], p[1]),
                                 _idea='A4 single character', _file='scan_single.tsv',
                                 _how='scan_single.py: the complete solution list of alpha conj(alpha) = n in Z[zeta_m] is empty for a character order m | exp G'))
def num(i): return int(i[1:])
lines = [TAB.join(['id', 'outcome', 'idea', 'how tested', 'key', 'class', 'domain', 'join.md (2026-11-15) had it'])]
setlines = [TAB.join(['id', 'key', 'set (elements of prod Z_a in lexicographic order: + - 0)', 'check', 'new'])]
conflicts = []
tally = collections.Counter(); run = collections.Counter(); agree = collections.Counter()
bycls = collections.Counter(); bydom = collections.Counter(); undec = collections.Counter()
for rid in sorted(rec, key=num):
    ds = rec[rid]
    for d in ds: run[d['_idea']] += 1
    dec = [d for d in ds if d['status'] in ('none', 'exists')]
    if not dec:
        undec[domain(ds[0]['key'])] += 1; continue
    verdicts = {d['status'] for d in dec}
    if len(verdicts) > 1: conflicts.append((rid, [(d['_file'], d['status']) for d in dec])); continue
    ideas = sorted({d['_idea'] for d in dec})
    d = dec[0]; key = d['key']
    outcome = 'set' if d['status'] == 'exists' else 'none'
    pj = prior.get(rid, 'not in its domain'); pj = {'undecided': 'undecided', 'none': 'none', 'exists': 'set'}.get(pj, pj)
    if pj in ('none', 'set') and pj != outcome: conflicts.append((rid, 'contradicts join.md: ' + pj + ' vs ' + outcome)); continue
    isnew = pj not in ('none', 'set')
    if len(ideas) > 1: agree[tuple(ideas)] += 1
    if not isnew: agree[('join.md', ideas[0])] += 1
    reasons = sorted({x['_idea'] + ': ' + re.sub(r'\s+', ' ', x['reason'])[:70] for x in dec})
    how = '; '.join(sorted({x['_how'] + ' (eng/' + x['_file'] + ')' for x in dec}))
    if outcome == 'set':
        inv, k, lam = J.parse_key(key)
        sets = sorted({x['set'] for x in dec if 'set' in x})
        for s_ in sets:
            good, why = check(k, lam, inv, s_); assert good, (rid, why)
        setlines.append(TAB.join([rid, key, sets[0], f'check_set.py: exact, k = {k}, every nonzero difference {lam} times', 'new' if isnew else 'join.md had a set']))
        how += '; set re-checked exactly by check_set.py (sets.tsv)'
    else:
        how += '; exploration only: floating-point LLL and enumeration, nothing in Lean'
    cl = cls_of.get(rid, 'unclassified'); dom = domain(key) + (', in the 2,036' if rid in prior else '')
    tally[('NEW' if isnew else 'known to join.md', outcome, ' + '.join(i.split()[0] for i in ideas))] += 1
    bycls[(cl, outcome, 'new' if isnew else 'join.md')] += 1
    bydom[(dom, outcome, 'new' if isnew else 'join.md')] += 1
    lines.append(TAB.join([rid, outcome, ' | '.join(reasons), how, key, cl, dom, pj]))
open(os.path.join(HERE, '..', 'results.tsv'), 'w', encoding='utf-8').write('\n'.join(lines) + '\n')
open(os.path.join(HERE, '..', 'sets.tsv'), 'w', encoding='utf-8').write('\n'.join(setlines) + '\n')
print('rows run:', len(rec), '| decided:', len(lines) - 1, '| sets:', len(setlines) - 1, '| conflicts:', conflicts)
print('runs per idea:', dict(run))
for k_, v_ in sorted(tally.items()): print('  ', k_, v_)
print('same verdict from two sources:', dict(agree))
print('by class:')
for k_, v_ in sorted(bycls.items()): print('  ', k_, v_)
print('by domain:')
for k_, v_ in sorted(bydom.items()): print('  ', k_, v_)
print('undecided by domain:', dict(undec))
newc = sum(v_ for k_, v_ in tally.items() if k_[0] == 'NEW')
print('NEW decided rows:', newc, '| new sets:', sum(v_ for k_, v_ in tally.items() if k_[0] == 'NEW' and k_[1] == 'set'), '| new none:', sum(v_ for k_, v_ in tally.items() if k_[0] == 'NEW' and k_[1] == 'none'))
