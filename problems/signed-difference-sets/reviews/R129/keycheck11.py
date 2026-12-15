"""keycheck.py's statement regexes and declaration parser, applied to the 11 cases at the working tree."""
import csv, sys
from pathlib import Path
sys.path.insert(0, str(Path('../../papers/P2/data/method').resolve()))
import keycheck as kc
L = Path('../../lean/SignedDifferenceSets')
cases = {'N28227': ('Answer/N28227', 'SignedDifferenceSets.Answer.N28227.hasSDS'),
 **{i: ('MaEPatternRows/Part01', f'SignedDifferenceSets.MaEPatternRows.{i}.not_hasSDS') for i in ['N16674','N16721','N41357','N61286']},
 'N51446': ('JoinCosetRows/Part36', 'SignedDifferenceSets.JoinCosetRows.n51446_not_hasSDS'),
 'N60368': ('JoinCosetRows/Part37', 'SignedDifferenceSets.JoinCosetRows.n60368_not_hasSDS'),
 'N23549': ('KleinJoinRows/Part05', 'SignedDifferenceSets.KleinJoinRows.n23549_not_hasSDS'),
 'N23579': ('KleinJoinRows/Part05', 'SignedDifferenceSets.KleinJoinRows.n23579_not_hasSDS'),
 'N3985': ('KleinJoinRows/Part16', 'SignedDifferenceSets.KleinJoinRows.n3985_not_hasSDS')}
rows = {r['id']: r for r in csv.DictReader(open('../../instances.csv', encoding='utf-8'))}
def check(cid, k_d=0, l_d=0, cyc=False, flip=False):
    f, name = cases[cid]
    thms, _ = kc.declarations(kc.strip_comments((L / (f + '.lean')).read_text(encoding='utf-8')))
    hits = [s for n, _, s in thms if n == name]
    if len(hits) != 1: return f'{len(hits)} theorems named {name}'
    stmt = hits[0]
    v, k, lam, ms = kc.KEY.fullmatch(rows[cid]['key']).groups()
    ms = [int(x) for x in ms.split(',')]
    k, lam = int(k) + k_d, int(lam) + l_d
    if cyc: ms = [int(v)]
    neg = (cid != 'N28227') != flip
    m = kc.DIRECT_STMT.match(stmt)
    if m:
        g = [int(x.split()[1]) for x in m.group(2).split(' × ')]
        ok = bool(m.group(1)) == neg and g == ms and int(m.group(3)) == k and int(m.group(4)) == lam
        return ('OK ' if ok else 'MISMATCH ') + stmt
    m = kc.GRP_STMT.match(stmt)
    if m:
        g1 = [int(x) for x in m.group(1).split(',')]; g2 = [int(x) for x in m.group(3).split(',')]
        ok = g1 == g2 == ms and bool(m.group(2)) == neg and int(m.group(4)) == k and int(m.group(5)) == lam
        return ('OK ' if ok else 'MISMATCH ') + stmt
    return 'UNPARSED ' + stmt
for cid in cases:
    r = check(cid); print(cid, r)
    ctl = [check(cid, k_d=1), check(cid, l_d=1), check(cid, flip=True)] + ([check(cid, cyc=True)] if ',' in rows[cid]['key'].split('[')[1] else [])
    assert all(not c.startswith('OK') for c in ctl), (cid, ctl)
print('controls rejected')
