# variants.py part parts sec maxpairs: theory-light variants of my own engine on lists with M > 24 (the range the
# target never tested directly). For each pair: the default list (descent + primes) against
#   (a) descent, no prime theory at all (every vector of trace norm <= phi(M) n of the twisted-invariant lattices),
#   (b) no descent (full rank phi(M)), primes,
#   (c) neither (plain enumeration in Z[zeta_M]).
# A variant that does not finish in `sec` is recorded as timeout. Appends `variant` lines to checked.tsv.
import sys, os, json, time
import xeng as X
part, parts, sec, maxpairs = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
U = [o for o in json.load(open('universe.json')) if o['M'] > 24]
U.sort(key=lambda o: (o['d'], o['M'], o['n']))
# spread over n inside each M: every pair with phi <= 12, then a thinning
sel = [o for o in U if o['d'] <= 12] + [o for i, o in enumerate([o for o in U if 12 < o['d'] <= 48]) if i % 3 == 0]
sel = [o for i, o in enumerate(sel[:maxpairs]) if i % parts == part]
OUT = 'checked.tsv'
def done():
    s = set()
    if os.path.exists(OUT):
        for l in open(OUT, encoding='utf-8'):
            p = l.split('\t')
            if p[0] == 'variant': s.add(p[1])
    return s
for o in sel:
    M, n = o['M'], o['n']; key = '(%d,%d)' % (M, n)
    if key in done(): continue
    st0 = X.Stats(); t0 = time.time()
    base = X.full_list(M, n, st0)
    out, bad = [], False; fin = 0
    for name, kw in (('descent, no primes', dict(use_primes=False)), ('no descent, primes', dict(descent=False)), ('no descent, no primes', dict(descent=False, use_primes=False))):
        st = X.Stats(); t1 = time.time(); X.DEADLINE = t1 + sec
        try:
            L = X.full_list(M, n, st, **kw); r = 'equal' if L == base else 'DIFFERENT (%d)' % len(L); fin += 1
            if L != base: bad = True
        except X.Timeout: r = 'timeout'
        X.DEADLINE = None
        out.append('%s: %s (rank %s, FP nodes %s)' % (name, r, st.get('rank'), st.get('fp_nodes')))
    stratum = 'phi %d, %s, %s, M>24' % (o['d'], 'ramified' if o['ram'] else 'unramified', 'split' if o['split'] else 'no split')
    line = '\t'.join(['variant', key, stratum, '', str(len(base)), 'DIFFERENT' if bad else ('EQUAL' if fin else 'not compared'), ' | '.join(out), '%.1f' % (time.time() - t0)]) + '\n'
    with open(OUT, 'a', encoding='utf-8') as f: f.write(line)
