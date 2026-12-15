"""X, A = 3 mod 4 on all primes = 1 mod 8 up to 1e5 (S(2,2), S(1,3) from actual cyclotomic numbers); and the
finite-part integer points WITHOUT the normalization/case filter."""
import numpy as np, itertools
from octic import prim_root, classes, cyclo, is_prime
from sweep import primes_upto, form_check
bad = 0
for p in primes_upto(100000):
    if p % 8 != 1: continue
    p = int(p); cls = classes(p, prim_root(p)); ok, (X, Y, A, B, case, i2) = form_check(p, cyclo(cls), cls)
    if X % 4 != 3 or A % 4 != 3: bad += 1; print("norm fails", p, X, A)
print("normalization failures:", bad)
