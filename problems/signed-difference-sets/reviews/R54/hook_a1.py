# hook_a1.py part parts step [max_rows]: the lists A1 rests on. Runs the target's A1 (join.py + spec4 lists, its copy in
# their_eng/, unchanged, hybrid off) on new A1 `none` rows, records every call norm_solutions(M, n, Bas) (the lattice
# and the list it returned) and replays each lattice in xeng.solve_in_lattice (exact). Appends `a1row` lines.
import sys, os, csv, re, math, time, json
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'their_eng'))
import join as J, spec4 as spec
import xeng as X
part, parts, step = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
maxrows = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
calls = []
orig = spec.norm_solutions
def wrapped(M, n, Bas, deadline, st):
    S = orig(M, n, Bas, deadline, st)
    calls.append((M, n, [[int(x) for x in r] for r in Bas], frozenset(tuple(int(x) for x in a) for a in S)))
    return S
spec.norm_solutions = wrapped
spec.install(0.0)
rows = list(csv.reader(open('../../ideator/2026-11-15-ant/results.tsv', encoding='utf-8'), delimiter='\t'))[1:]
sel = []
for r in rows:
    if r[1] != 'none' or 'A1' not in r[2] or r[7] in ('none', 'set'): continue
    inv, k, lam = J.parse_key(r[4])
    sel.append((math.prod(inv), int(r[0][1:]), r))
sel.sort()
sel = [s for i, s in enumerate(sel) if i % step == 0]
sel = [s for i, s in enumerate(sel) if i % parts == part][:maxrows]
OUT = 'checked.tsv'
def done():
    s = set()
    if os.path.exists(OUT):
        for l in open(OUT, encoding='utf-8'):
            p = l.split('\t')
            if p[0] == 'a1row': s.add(p[1])
    return s
for v, _, r in sel:
    rid, key = r[0], r[4]
    if rid in done(): continue
    inv, k, lam = J.parse_key(key)
    calls.clear(); spec._FULL.clear(); J._CO_CACHE.clear(); spec.STATS.clear(); t0 = time.time()
    try:
        res = J.decide(inv, k, lam, caps=dict(list_sec=40, join_sec=30, list_nodes=12_000_000), sym=True, tag='hook_' + rid)
        status = res['status'] + ': ' + str(res.get('reason', ''))
    except Exception as e:
        status = 'engine error: ' + repr(e)[:150]
    t1 = time.time() - t0
    seen, eq, diff, tmo, maxrank, examples = set(), 0, 0, 0, 0, []
    for (M, n, Bas, S) in calls:
        hk = (M, n, json.dumps(Bas))
        if hk in seen: continue
        seen.add(hk)
        st = X.Stats(); X.DEADLINE = time.time() + 150
        try:
            mine = X.solve_in_lattice(M, n, Bas, st)
            if frozenset(mine) == S: eq += 1
            else: diff += 1; examples.append('(%d,%d) rank %d: target %d, mine %d' % (M, n, len(Bas), len(S), len(mine)))
        except X.Timeout: tmo += 1
        X.DEADLINE = None
        maxrank = max(maxrank, len(Bas))
    mine_s = '%d lattice lists replayed: %d equal, %d different, %d timeout (max rank %d)' % (len(seen), eq, diff, tmo, maxrank)
    verdict = 'DIFFERENT' if diff else ('EQUAL' if eq and not tmo else ('EQUAL (partly)' if eq else 'not compared'))
    line = '\t'.join(['a1row', rid, key + '; ' + r[2][:60], status, mine_s + ('; ' + '; '.join(examples[:3]) if examples else ''), verdict, 'target A1 rerun from its copy (hybrid off, 40 s + 30 s); every lattice (M, n, Bas) it enumerated redone by xeng.solve_in_lattice', '%.1f+%.1f' % (time.time() - t0 - t1, t1)]) + '\n'
    with open(OUT, 'a', encoding='utf-8') as f: f.write(line)
