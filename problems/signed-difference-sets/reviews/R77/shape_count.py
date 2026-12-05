import collections
from rows import *
cnt = collections.Counter(); ex = []
for rid, st, v, k, lam, inv in rows():
    if shape_primes(v, k, lam, inv):
        cnt[st] += 1
        if st == 'exists': ex.append((rid, v, k, lam, inv))
print(cnt, ex[:10])
