# NL_n(r) = (n^2, r(n+1), -n + r^2 + 3r, r^2 + r); check SRG identity and lambda - mu = 2 at r = n/2 + 1.
for m in range(3, 9):
    n = 2**m
    for r in (n//2 + 1, n//2 - 2):
        v, k, lam, mu = n*n, r*(n+1), -n + r*r + 3*r, r*r + r
        assert k*(k - lam - 1) == (v - k - 1)*mu
        # binary projective two-weight code from the point set: length k, dim 2m, weights (k - chi)/2, chi in {r, r - n}
        w = sorted(((k - r)//2, (k - r + n)//2))
        print(m, n, r, (v, k, lam, mu), "lam-mu =", lam - mu, "code [%d,%d] weights %s" % (k, 2*m, w),
              "SDS" if r == n//2 + 1 else "", (v, k + 1, mu) if r == n//2 + 1 else "")
