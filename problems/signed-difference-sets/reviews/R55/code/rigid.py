import math, rows, s8_check as s8
def pfree(w, p):
    while w % p == 0: w //= p
    return w
def rigid(v, k, lam, shape):
    n = k - lam; m = math.isqrt(n)
    if m * m != n: return False
    e = math.lcm(*shape)
    for p in s8.factor(m):
        ep = pfree(e, p)
        for w in range(3, ep + 1):
            if ep % w == 0 and not s8.selfconj_mod(p, w): return False
    return True
