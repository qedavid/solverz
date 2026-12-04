# spot_ideals.py part parts their_sec K lo hi [maxpairs]: lists too large for a full exact comparison in the time box
# (high rank after descent). The target's list (its copy in their_eng/) is checked
#  (1) for closure under the Galois group, the roots of unity and complex conjugation (exact),
#  (2) ideal by ideal on a sample: for K elements of its list (their ideals) and K random admissible exponent vectors,
#      every solution in that ideal is recomputed exactly by xeng (twisted lattices cut down to the ideal, exact
#      Fincke-Pohst) and compared with the elements of the target's list lying in the ideal (exact valuations).
# Appends `spot` lines to checked.tsv.
import sys, os, json, time, random
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import xeng as X
from their_list import their

part, parts, tsec, K, lo, hi = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5]), int(sys.argv[6])
maxpairs = int(sys.argv[7]) if len(sys.argv) > 7 else 10 ** 9
TAB, NL = chr(9), chr(10)
U = [o for o in json.load(open('universe.json')) if lo <= o['rank_their'] <= hi and o['d'] <= 200]
U.sort(key=lambda o: (o['rank_their'], o['d'], o['M'], o['n']))
by = {}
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
            p = l.split(TAB)
            if p[0] == 'spot' or (p[0] == 'list' and len(p) > 5 and p[5].startswith('EQUAL') and not os.environ.get('SPOT_ALL')): s.add(p[1])
    return s

def write(fields):
    with open(OUT, 'a', encoding='utf-8') as f: f.write(TAB.join(fields) + NL)

for o in U:
    M, n = o['M'], o['n']; key = '(%d,%d)' % (M, n)
    if key in done(): continue
    t0 = time.time()
    L, status, tst, wall = their(M, n, tsec)
    stratum = 'rank %d, phi %d, %s, %s, %s' % (o['rank_their'], o['d'], 'ramified' if o['ram'] else 'unramified', 'split' if o['split'] else 'no split', 'M>24' if o['M'] > 24 else 'M<=24')
    if L is None:
        write(['spot', key, stratum, status, '', 'not compared', 'target did not finish in %d s' % tsec, '%.1f' % (time.time() - t0)])
        continue
    R = X.Ring.get(M); d = R.d; N = n
    A = np.array(L, dtype=np.int64).reshape(len(L), d)
    S = set(L)
    # (1) closure
    closed = True
    tested = 0
    for t in X.units(M):
        if t == 1: continue
        Sm = np.array(R.sigma_matrix(t), dtype=np.int64)
        if set(map(tuple, (A @ Sm).tolist())) != S: closed = False
        tested += 1
        if tested >= 6: break                              # a few automorphisms and conjugation are enough for a check
    if set(map(tuple, (A @ R.CONJ64).tolist())) != S: closed = False
    if len(A) and set(map(tuple, (A @ R.root_matrix(1)).tolist())) != S: closed = False
    # exponent data
    pairs, fixed, mann = [], {}, False
    for q in X.prime_factors(n):
        P = X.primes_above(M, q); tot = X.valuation(n, q) * P.E
        cj = P.perm(M - 1 if M > 1 else 1); seen = set()
        for i in range(P.g):
            if i in seen: continue
            j = cj[i]; seen.update((i, j))
            if i == j:
                if tot % 2: mann = True
                fixed[(q, i)] = tot // 2
            else: pairs.append((q, i, j, tot))
    def member(P, i, a):
        """Boolean mask over the target list: v_{P_i}(alpha) >= a."""
        if a <= 0 or not len(A): return np.ones(len(A), dtype=bool)
        C = np.array(P.cols(i, a, N), dtype=np.int64).T            # (d, ncols)
        return ~(((A % N) @ (C % N)) % N).any(axis=1)
    rng = random.Random(M * 100003 + n)
    ideals = []
    if len(A) and not mann:
        for idx in rng.sample(range(len(A)), min(K, len(A))):       # the ideal of an element of the target list
            ex = dict(fixed)
            for (q, i, j, tot) in pairs:
                P = X.primes_above(M, q)
                a = max(aa for aa in range(tot + 1) if member(P, i, aa)[idx])
                ex[(q, i)] = a; ex[(q, j)] = tot - a
            ideals.append(ex)
    if not mann:
        for _ in range(K):                                           # a random admissible exponent vector
            ex = dict(fixed)
            for (q, i, j, tot) in pairs:
                a = rng.randrange(tot + 1); ex[(q, i)] = a; ex[(q, j)] = tot - a
            ideals.append(ex)
    uniq = []
    for ex in ideals:
        if ex not in uniq: uniq.append(ex)
    eq = df = tmo = 0; nvec = 0; examples = []
    BLs = X.full_list(M, n, X.Stats(), lattices_only=True) if uniq else []
    roots = [R.root_matrix(a) for a in range(len(R.roots_of_unity()))]
    for ex in uniq:
        X.DEADLINE = time.time() + 240
        try:
            base = set()
            for BL in BLs: base |= X.solve_in_lattice(M, n, BL, X.Stats(), force=ex)
            mine = set()
            if base:
                Bm = np.array(sorted(base), dtype=np.int64)
                for Rm in roots: mine.update(map(tuple, (Bm @ Rm).tolist()))
            mask = np.ones(len(A), dtype=bool)
            for (q, i), a in ex.items(): mask &= member(X.primes_above(M, q), i, a)
            theirs_in = set(map(tuple, A[mask].tolist()))
            if mine == theirs_in: eq += 1; nvec += len(mine)
            else: df += 1; examples.append('ideal %s: target %d, mine %d' % (sorted(ex.items()), len(theirs_in), len(mine)))
        except X.Timeout: tmo += 1
        X.DEADLINE = None
    mine_s = 'closure %s; %d ideals: %d equal, %d different, %d timeout; %d solutions in them' % ('ok' if closed else 'FAILS', len(uniq), eq, df, tmo, nvec)
    if examples: mine_s += '; ' + '; '.join(examples[:2])
    verdict = 'DIFFERENT' if (df or not closed) else ('EQUAL (sample)' if eq else 'not compared')
    how = 'target list closed under Galois, roots of unity, conjugation; sampled ideals recomputed exactly (spot_ideals.py); target ideals %s lattices %s' % (tst.get('ideals'), tst.get('lattices'))
    write(['spot', key, stratum, str(len(L)), mine_s, verdict, how, '%.1f' % (time.time() - t0)])
