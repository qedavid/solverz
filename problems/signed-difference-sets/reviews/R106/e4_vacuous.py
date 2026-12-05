"""F2: for any (v,k,lambda) with k(k-1) = lambda(v-1) and 1 <= k <= v-1, a prime p dividing v and n = k - lambda has p^2 | n.

Proof: k^2 = lambda v + n gives p | k; n(v-1) = k(v-k) then has p^2 | RHS and p does not divide v-1. Brute-force check."""
import sys
VMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
count = bad = 0
for v in range(3, VMAX + 1):
    for k in range(1, v):
        if (k * (k - 1)) % (v - 1):
            continue
        lam = k * (k - 1) // (v - 1); n = k - lam
        assert k * k == lam * v + n and n * (v - 1) == k * (v - k)
        if n == 0:
            continue
        q, m = 2, v
        while m > 1:
            if m % q == 0:
                while m % q == 0:
                    m //= q
                if n % q == 0:
                    count += 1
                    if n % (q * q):
                        bad += 1
                        print("p || n with p | v:", v, k, lam, n, q)
            q += 1
print(f"v <= {VMAX}: {count} (parameter set, prime p | gcd(v,n)) pairs, of which p || n: {bad}")
