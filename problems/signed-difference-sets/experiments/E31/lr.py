"""Littlewood-Richardson positivity: an abelian p-group of type lam has a subgroup of
type mu with quotient of type nu iff c^lam_{mu,nu} > 0 (Green / Klein)."""
from functools import lru_cache

def lr_coeff(lam, mu, nu):
    lam = list(lam); mu = list(mu) + [0] * (len(lam) - len(mu)); nu = list(nu)
    if len(mu) > len(lam) or any(m > l for m, l in zip(mu, lam)): return 0
    if sum(lam) != sum(mu) + sum(nu): return 0
    rows = len(lam); T = [dict() for _ in range(rows)]
    count = [0]
    cnt = [0] * (len(nu) + 1)
    def fill(i, j, prevrow_val):
        # fill row i from right to left (reading order), position j decreasing
        if i == rows:
            if all(cnt[a] == nu[a] for a in range(len(nu))): count[0] += 1
            return
        if j < mu[i]:
            fill(i + 1, lam[i + 1] - 1 if i + 1 < rows else 0, None); return
        # value at (i, j): <= value at (i, j+1) (row weakly increasing left to right, we go right to left)
        hi = T[i].get(j + 1, len(nu) - 1)
        lo = 0
        if i > 0 and j in T[i - 1]: lo = T[i - 1][j] + 1
        elif i > 0 and j < mu[i - 1]: lo = 0
        for a in range(lo, hi + 1):
            if cnt[a] >= nu[a]: continue
            if a > 0 and cnt[a] + 1 > cnt[a - 1]: continue
            T[i][j] = a; cnt[a] += 1
            fill(i, j - 1, a)
            cnt[a] -= 1; del T[i][j]
    if rows == 0: return 1 if not nu else 0
    fill(0, lam[0] - 1, None)
    return count[0]

def has_sub(lam, mu, nu):
    return lr_coeff(tuple(lam), tuple(mu), tuple(nu)) > 0
