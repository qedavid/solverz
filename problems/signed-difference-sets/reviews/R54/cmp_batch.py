# cmp_batch.py part parts mine_sec their_sec [minrank maxrank]: every (M, n) of universe.json, my exact list against the
# target engine's list. Appends one line per list to checked.tsv. Resumable (skips lists already in checked.tsv).
import sys, os, time, json
import xeng as X
from their_list import their
part, parts, msec, tsec = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), float(sys.argv[4])
lo, hi = (int(sys.argv[5]), int(sys.argv[6])) if len(sys.argv) > 6 else (0, 10 ** 9)
U = json.load(open('universe.json'))
U.sort(key=lambda o: (o['rank_their'], o['d'], o['ideals'], o['M'], o['n']))
MAXD = int(os.environ.get('MAXD', '100000')); MIND = int(os.environ.get('MIND', '0'))
U = [o for o in U if MIND < o['d'] <= MAXD]
U = [o for i, o in enumerate(U) if i % parts == part and lo <= o['rank_their'] <= hi]
if os.environ.get('ORDER') == 'strata':                 # round-robin over the ranks, cheap (small phi) first inside each
    by = {}
    for o in U: by.setdefault(o['rank_their'], []).append(o)
    U = []
    while any(by.values()):
        for r in sorted(by):
            if by[r]: U.append(by[r].pop(0))
OUT = 'checked.tsv'
def done():
    s = set()
    if os.path.exists(OUT):
        for l in open(OUT, encoding='utf-8'):
            p = l.split('\t')
            if p[0] == 'list': s.add(p[1])
    return s
for o in U:
    M, n = o['M'], o['n']; key = '(%d,%d)' % (M, n)
    if key in done(): continue
    st = X.Stats(); t0 = time.time(); X.DEADLINE = t0 + msec
    try: mine = X.full_list(M, n, st); ms = str(len(mine))
    except X.Timeout: mine, ms = None, 'timeout'
    except Exception as e: mine, ms = None, 'error: ' + repr(e)[:80]
    X.DEADLINE = None; t1 = time.time() - t0
    L, status, tst, wall = their(M, n, tsec)
    ts = str(len(L)) if L is not None else status
    if mine is not None and L is not None: verdict = 'EQUAL' if L == mine else 'DIFFERENT'
    else: verdict = 'not compared'
    if st.get('shorter_in_full_ideal'): verdict += ' SHORTER-VECTOR'
    stratum = 'rank %d (mine %d), phi %d, %s, %s, %s' % (o['rank_their'], st.get('rank', -1), o['d'], 'ramified' if o['ram'] else 'unramified', 'split' if o['split'] else 'no split', 'M>24' if M > 24 else 'M<=24')
    how = 'xeng.full_list (exact; lattices %s, FP nodes %s) vs spec4.full_solutions (ideals %s, lattices %s); %d none rows use it (%d new)' % (st.get('lattices'), st.get('fp_nodes'), tst.get('ideals'), tst.get('lattices'), o['nrows'], o['new'])
    line = '\t'.join(['list', key, stratum, ts, ms, verdict, how, '%.1f+%.1f' % (t1, wall)]) + '\n'
    with open(OUT, 'a', encoding='utf-8') as f: f.write(line)
