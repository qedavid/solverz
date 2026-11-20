"""Check 3a: every known set (main + worktree objects/) with n = m^2, m >= 2: verify it is an SDS exactly, then for EVERY
self-conjugate e (all divisors of exp G, own test) compute the contraction W on G/eG and check
h W(x) = sum D mod m for all x, sum W^2 = n + lam c, |W| <= c; and that the count system (exact DP) is feasible.
Also the broken-hypothesis control: for e NOT self-conjugate, how often the congruence fails on real sets."""
import os, re, math, itertools, collections, sys
import numpy as np
from rlib import selfconj, primes, lcm_all, divisors, counts_feasible
ROOT = r'F:/WIN_DATA/Documents/Coding/solverz'
DIRS = [ROOT + '/problems/signed-difference-sets/objects', ROOT + '/.worktrees/signed-difference-sets/problems/signed-difference-sets/objects']
HDR = re.compile(r'((?:C\d+x)*C\d+)\s*\((\d+),(\d+),(-?\d+)\)')
def load(p):
    L = open(p, encoding='utf-8').read().split('\n')
    mm = HDR.match(L[0].strip())
    dims = tuple(int(x[1:]) for x in mm[1].split('x')); v, k, lam = int(mm[2]), int(mm[3]), int(mm[4])
    D = np.zeros(dims, dtype=np.int64)
    for line in L[1:]:
        a = line.split()
        if not a: continue
        D[tuple(int(x) for x in a[:-1])] = {'+': 1, '-': -1}[a[-1]]
    return dims, v, k, lam, D
def is_sds(D, k, lam):
    F = np.fft.fftn(D.astype(float)); A = np.rint(np.fft.ifftn(np.abs(F) ** 2).real).astype(np.int64).ravel()
    return int(np.abs(D).sum()) == k and A[0] == k and np.all(A[1:] == lam)
def contract(D, dims, e):
    q = tuple(math.gcd(a, e) for a in dims); W = np.zeros(q, dtype=np.int64)
    for idx in np.argwhere(D != 0):
        W[tuple(int(i) % qq for i, qq in zip(idx, q))] += D[tuple(idx)]
    return W, int(np.prod(q))
