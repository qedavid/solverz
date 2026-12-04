# certsize.py M:n ...: size of a completeness certificate for the list of alpha in Z[zeta_M] with alpha conj(alpha) = n:
# lattices (one per ideal class of choices) and Fincke-Pohst nodes, in three variants.
import sys, time, os
import join as J, spec4 as spec
spec.LATMIN = os.path.join(spec.HERE, 'latmin2.exe')
for arg in sys.argv[1:]:
    M, n = map(int, arg.split(':'))
    for name, nd, sr, sa in (('descent + all primes', False, False, False), ('descent + unramified primes', False, True, False), ('descent, no primes', False, False, True), ('no descent, all primes', True, False, False)):
        spec.NO_DESCENT, spec.SKIP_RAMIFIED, spec.SKIP_ALL_PRIMES = nd, sr, sa
        spec._FULL.clear(); st = {}; t0 = time.time()
        try: S = spec.full_solutions(M, n, time.time() + 40, st); res = len(S)
        except J.Cut as e: res = 'cut: ' + str(e)
        print(f"M={M} n={n} {name}: solutions {res}, rank {st.get('rank')}, ideals {st.get('ideals')}, lattices {st.get('lattices')}, FP nodes {st.get('fp_nodes')}, {round(time.time() - t0, 1)} s", flush=True)
