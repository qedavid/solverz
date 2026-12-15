"""R143: the smallest F of Theorem 6.4 against Tan's F(u, n) and the chains of Corollary 6.3, gcd(u, n) = 1."""
import math
from collections import Counter

from sweep import F_schmidt, chain_Fs, divisors, in_M

c = Counter()
ex = {}
for u in range(2, 241):
    for n in range(2, 200):
        if math.gcd(u, n) != 1:
            continue
        F0 = F_schmidt(u, n)
        Fu = min(F for F in divisors(u)
                 if all(math.gcd(1 + F * j, u) == 1 and in_M(1 + F * j, n, u) for j in range(u // F)))
        Fc = min(chain_Fs(u, n))
        key = (f"F(u,n)/F_6.4 = {F0 // Fu if F0 % Fu == 0 else F0 / Fu}", f"F_chain/F(u,n) = {Fc // F0 if Fc % F0 == 0 else Fc / F0}")
        c[key] += 1
        ex.setdefault(key, (u, n, F0, Fu, Fc))
for key in sorted(c):
    print(key, c[key], "first (u, n, F(u,n), F of Thm 6.4, chain F):", ex[key])
