# death.py <out.tsv> <sec per quotient> <ids...|@file>: for a cyclic row that A3 calls none, the smallest quotient Z_d (d | v)
# that carries no vector: integer c on Z_d, |c| <= v/d, support/parity as for coset sums, every nontrivial character
# value of modulus^2 n, sum s. d with gcd(d, n) = 1 is a "no contraction" kill (C10's territory); otherwise the
# ramified characters are needed.
import sys, os, math, time, json, glob
os.environ.setdefault('OMP_NUM_THREADS', '1'); os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np
import join as J, spec4 as spec
from cyc2 import make_row_all
def quotient_has_vector(v, k, lam, d, sec):
    n = k - lam; s = math.isqrt(n + lam * v); f = v // d
    row = make_row_all([d], k, lam)          # only the group Z_d is used; n, k as passed below
    pp = {J.part(d, [p]) for p in J.prime_factors(d)}
    st = {}
    out = spec.spectral_setup(row, 1, [np.array([h]) for h in range(d)], f, n, k, [s], time.time() + sec, st, 50, lambda c: c['w'] in pp)
    return any(spec.exact_ok(row, 1, X, n, lam * f) for X in out)
if __name__ == '__main__':
    out, sec = sys.argv[1], float(sys.argv[2])
    ids = sys.argv[3:]
    if ids and ids[0].startswith('@'): ids = open(ids[0][1:]).read().split()
    keys = dict(l.rstrip('\n').split('\t')[:2] for l in open('open_rows.tsv') if l.strip())
    done = set(l.split('\t')[0] for l in open(out)) if os.path.exists(out) else set()
    with open(out, 'a') as f:
        for rid in ids:
            if rid in done: continue
            inv, k, lam = J.parse_key(keys[rid]); v = inv[0]; n = k - lam
            res, path = 'none found', []
            for d in [d for d in range(2, v + 1) if v % d == 0]:
                try: has = quotient_has_vector(v, k, lam, d, sec)
                except J.Cut as e: path.append(f'{d}:cut'); continue
                except Exception as e: path.append(f'{d}:error'); continue
                path.append(f"{d}:{'yes' if has else 'NO'}")
                if not has: res = f"{d}\t{'coprime' if math.gcd(d, n) == 1 else 'shares a prime with n'}"; break
            f.write(f"{rid}\t{keys[rid]}\t{res}\t{' '.join(path)}\n"); f.flush()
