# scan_single.py <out.tsv> <sec per pair> <total sec>: for every open row and every m | exp G, m > 1: is there any
# alpha in Z[zeta_m] with alpha conj(alpha) = n? (theorem-free: ideals + minimal vectors). An empty set kills the row.
import sys, os, time, math, re, json
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import join as J, spec3 as spec
out, per, total = sys.argv[1], float(sys.argv[2]), float(sys.argv[3])
RANKMAX = int(sys.argv[4]) if len(sys.argv) > 4 else 8
rows = [l.rstrip('\n').split('\t') for l in open('open_rows.tsv') if l.strip()]
pairs = {}
for rid, key in rows:
    inv, k, lam = J.parse_key(key); n = k - lam; E = math.lcm(*inv)
    for m in range(2, E + 1):
        if E % m == 0: pairs.setdefault((m, n), []).append(rid)
order = sorted(pairs, key=lambda p: (J.phi(p[0]), p[0], p[1]))
done = set()
if os.path.exists(out):
    for l in open(out):
        p = l.split('\t'); done.add((int(p[0]), int(p[1])))
# pairs settled by an earlier scan file (solved, not skipped or cut) are not redone
for prev in sys.argv[5:]:
    if os.path.exists(prev):
        for l in open(prev):
            p = l.split(chr(9))
            if len(p) > 2 and p[2].isdigit(): done.add((int(p[0]), int(p[1])))
t0 = time.time()
with open(out, 'a') as f:
    for (m, n) in order:
        if (m, n) in done: continue
        if time.time() - t0 > total: break
        # cheap pre-test: rank after descent (phi(m) / largest cyclic subgroup fixing the primes above n)
        Tp = set(t for t in range(1, m + 1) if math.gcd(t, m) == 1)
        for q in J.prime_factors(n):
            mq = m
            while mq % q == 0: mq //= q
            gq = J.generated(q % mq, mq) if mq > 1 else {0}
            Tp = {t for t in Tp if mq == 1 or (t % mq) in gq}
        r = max(J.mult_order(t, m) for t in Tp)
        if J.phi(m) // r > RANKMAX:
            f.write(chr(9).join([str(m), str(n), 'skipped: rank %d' % (J.phi(m) // r), '0', 'null', str(len(pairs[(m, n)])), '']) + chr(10)); continue
        st = {}; t1 = time.time()
        try:
            S = spec.full_solutions(m, n, time.time() + per, st); res = str(len(S))
        except J.Cut as e: res = 'cut:' + str(e)
        except Exception as e: res = 'error:' + repr(e)[:100]
        spec._FULL.clear()
        f.write(f"{m}\t{n}\t{res}\t{round(time.time() - t1, 2)}\t{json.dumps(st.get('full'))}\t{len(pairs[(m, n)])}\t{','.join(pairs[(m, n)][:400])}\n"); f.flush()
