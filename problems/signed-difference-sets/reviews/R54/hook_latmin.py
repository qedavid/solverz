# hook_latmin.py part parts their_sec every minrank maxrank [maxpairs]: the target's floating-point kernel, lattice by
# lattice. Runs the target's full_solutions (copy in their_eng/) on lists of the universe with the given rank after
# descent; every call of latmin3.exe is intercepted: its input (exact Gram, integer bases) is re-enumerated exactly
# (xeng.lll_integral / lll_rows + xeng.enum_exact) for every `every`-th lattice that latmin reported as complete, and
# the vectors of norm = bound and the number of shorter ones are compared. Appends `latmin` lines to checked.tsv.
import sys, os, json, time, subprocess
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'their_eng'))
import join as J, spec4 as spec
import xeng as X
part, parts, tsec, every, lo, hi = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
maxpairs = int(sys.argv[7]) if len(sys.argv) > 7 else 10 ** 9
MYCAP = 300000
stat = {}
counter = [0]
def verify(text, stdout):
    it = iter(text.split())
    d, nlat, bound, cap = int(next(it)), int(next(it)), int(next(it)), int(next(it))
    G = [[int(next(it)) for _ in range(d)] for _ in range(d)]
    Ws = [[[int(next(it)) for _ in range(d)] for _ in range(d)] for _ in range(nlat)]
    res = []
    for line in stdout.split(chr(10)):
        p = line.split()
        if not p: continue
        if p[0] == 'L': res.append([p[2] == 'ok', set(), 0])
        elif p[0] == 'v':
            if int(p[1]) == bound: res[-1][1].add(tuple(int(t) for t in p[2:]))
            else: res[-1][2] += 1
    if len(res) != nlat: stat['parse'] = stat.get('parse', 0) + 1; return
    for idx in range(nlat):
        ok, theirs, their_short = res[idx]
        if not ok: stat['their_cut'] = stat.get('their_cut', 0) + 1; continue
        counter[0] += 1
        if counter[0] % every: continue
        W = Ws[idx]
        B = X.lll_rows(X.lll_integral(W, G), G)
        try: vecs, nodes, nshort = X.enum_exact(X.gram(B, G), bound, MYCAP)
        except X.Cap: stat['my_cap'] = stat.get('my_cap', 0) + 1; continue
        mine = {tuple(sum(y[r] * B[r][c] for r in range(d)) for c in range(d)) for y, _ in vecs}
        if mine == theirs and nshort == their_short: stat['equal'] = stat.get('equal', 0) + 1
        else:
            stat['different'] = stat.get('different', 0) + 1
            stat.setdefault('examples', []).append('rank %d: target %d (+%d shorter), mine %d (+%d shorter)' % (d, len(theirs), their_short, len(mine), nshort))
            with open(os.path.join(HERE, 'logs', 'latmin_diff_%d_%d.txt' % (os.getpid(), stat['different'])), 'w') as f:
                f.write(json.dumps(dict(d=d, bound=bound, G=G, W=W, theirs=sorted(theirs), mine=sorted(mine))))
        stat['vectors'] = stat.get('vectors', 0) + len(mine)
orig_run = subprocess.run
def run(args, **kw):
    out = orig_run(args, **kw)
    try:
        if isinstance(args, (list, tuple)) and 'latmin' in os.path.basename(args[0]):
            verify(open(args[1]).read(), out.stdout)
    except X.Timeout: pass
    return out
subprocess.run = run
U = json.load(open('universe.json'))
U = [o for o in U if lo <= o['rank_their'] <= hi]
U.sort(key=lambda o: (o['rank_their'], o['d'], o['M'], o['n']))
by = {}                                                # round-robin over the ranks, small phi first inside each
for o in U: by.setdefault(o['rank_their'], []).append(o)
U = []
while any(by.values()):
    for r in sorted(by):
        if by[r]: U.append(by[r].pop(0))
U = [o for i, o in enumerate(U) if i % parts == part][:maxpairs]
OUT = 'checked.tsv'
def done():
    s = set()
    if os.path.exists(OUT):
        for l in open(OUT, encoding='utf-8'):
            p = l.split('\t')
            if p[0] == 'latmin': s.add(p[1])
    return s
for o in U:
    M, n = o['M'], o['n']; key = '(%d,%d)' % (M, n)
    if key in done(): continue
    stat.clear(); st = {}; t0 = time.time()
    try:
        S = spec.full_solutions(M, n, time.time() + tsec, st); status = str(len(S))
    except J.Cut as e: status = 'cut: ' + str(e)
    except Exception as e: status = 'error: ' + repr(e)[:80]
    spec._FULL.clear()
    eq, df = stat.get('equal', 0), stat.get('different', 0)
    mine_s = '%d lattices re-enumerated exactly: %d equal, %d different; skipped: %d my cap, %d cut by the target; %d vectors' % (eq + df, eq, df, stat.get('my_cap', 0), stat.get('their_cut', 0), stat.get('vectors', 0))
    if df: mine_s += '; ' + '; '.join(stat['examples'][:3])
    stratum = 'rank %d, phi %d, %s, %s' % (o['rank_their'], o['d'], 'ramified' if o['ram'] else 'unramified', 'split' if o['split'] else 'no split')
    line = '\t'.join(['latmin', key, stratum, status, mine_s, 'DIFFERENT' if df else ('EQUAL' if eq else 'not compared'), 'every %d-th lattice latmin3.exe closed, same Gram and basis, exact LLL + exact Fincke-Pohst (hook_latmin.py); target stats ideals %s lattices %s' % (every, st.get('ideals'), st.get('lattices')), '%.1f' % (time.time() - t0)]) + '\n'
    with open(OUT, 'a', encoding='utf-8') as f: f.write(line)
