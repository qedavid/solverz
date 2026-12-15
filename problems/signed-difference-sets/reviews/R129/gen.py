"""From instances.csv keys, write Batch11.lean: each case's plain statement, closed by its theorem; axioms; controls."""
import csv, re, sys
ROOT = '../../instances.csv'
NS = 'SignedDifferenceSets'
cases = {
 'N28227': (f'{NS}.Answer.N28227.hasSDS', False, 'Answer.N28227'),
 'N16674': (f'{NS}.MaEPatternRows.N16674.not_hasSDS', False, 'MaEPatternRows.Part01'),
 'N16721': (f'{NS}.MaEPatternRows.N16721.not_hasSDS', False, 'MaEPatternRows.Part01'),
 'N41357': (f'{NS}.MaEPatternRows.N41357.not_hasSDS', False, 'MaEPatternRows.Part01'),
 'N61286': (f'{NS}.MaEPatternRows.N61286.not_hasSDS', False, 'MaEPatternRows.Part01'),
 'N51446': (f'{NS}.JoinCosetRows.n51446_not_hasSDS', True, 'JoinCosetRows.Part36'),
 'N60368': (f'{NS}.JoinCosetRows.n60368_not_hasSDS', True, 'JoinCosetRows.Part37'),
 'N23549': (f'{NS}.KleinJoinRows.n23549_not_hasSDS', True, 'KleinJoinRows.Part05'),
 'N23579': (f'{NS}.KleinJoinRows.n23579_not_hasSDS', True, 'KleinJoinRows.Part05'),
 'N3985':  (f'{NS}.KleinJoinRows.n3985_not_hasSDS', True, 'KleinJoinRows.Part16'),
}
KEY = re.compile(r'SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)')
rows = {r['id']: r for r in csv.DictReader(open(ROOT, encoding='utf-8'))}
mods = sorted({m for _, _, m in cases.values()})
out = ['import ' + f'{NS}.Statement'] + [f'import {NS}.{m}' for m in mods] + ['', f'open {NS}', '']
ctl = []
for cid, (thm, needs_inst, _) in cases.items():
    v, k, lam, ms = KEY.fullmatch(rows[cid]['key']).groups()
    ms = [int(x) for x in ms.split(',')]
    prod = 1
    for m in ms: prod *= m
    assert prod == int(v), cid
    assert all(ms[i + 1] % ms[i] == 0 for i in range(len(ms) - 1)), cid
    grp = ' × '.join(f'ZMod {m}' for m in ms)
    pos = cid == 'N28227'
    stmt = lambda kk, ll, g=grp: f'{"" if pos else "¬ "}HasSDS ({g}) {kk} ({ll} : ℤ)'
    term = f'{thm} _' if needs_inst else thm
    out += [f'-- {cid} {rows[cid]["key"]}', f'example : {stmt(k, lam)} := {term}', f'#print axioms {thm}', '']
    # controls: k+1, lam+1, cyclic group (if not already cyclic): must NOT typecheck
    bad = [stmt(int(k) + 1, lam), stmt(k, int(lam) + 1)]
    if len(ms) > 1: bad.append(stmt(k, lam, f'ZMod {v}'))
    bad.append(('HasSDS' if not pos else '¬ HasSDS') + f' ({grp}) {k} ({lam} : ℤ)')
    for b in bad:
        ctl += [f'-- control {cid}', f'example : {b} := by', f'  fail_if_success exact {term}', '  sorry', '']
open('Batch11.lean', 'w', encoding='utf-8').write('\n'.join(out + ctl))
print('\n'.join(out))
print(len(ctl) // 5, 'controls')
