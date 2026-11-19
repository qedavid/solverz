"""Independent helpers (H93 refuter): parse known sets, group ops, exact checks."""
import re, glob, os, numpy as np
from math import gcd
WT = r"problems/signed-difference-sets"
MAIN = r"problems/signed-difference-sets"

def factor(n):
    f = {}; d = 2
    while d * d <= n:
        while n % d == 0: f[d] = f.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def load_objects():
    """Yield (name, dims, v, k, lam, D ndarray of shape dims) from objects/ (worktree and main), deduplicated."""
    seen = set()
    for root in (WT, MAIN):
        for f in sorted(glob.glob(os.path.join(root, 'objects', '*.txt'))):
            lines = open(f, encoding='utf-8').read().split('\n')
            m = re.match(r'(\S+)\s+\((\d+),(\d+),(-?\d+)\)', lines[0])
            if not m: continue
            dims = [int(x) for x in m[1].lstrip('C').split('xC')]
            v, k, lam = int(m[2]), int(m[3]), int(m[4])
            D = np.zeros(dims, dtype=np.int64)
            for l in lines[1:]:
                c = l.split()
                if not c: continue
                *xs, s = c
                D[tuple(int(x) for x in xs)] = 1 if s == '+' else -1
            key = (tuple(dims), lam, D.tobytes())
            if key in seen: continue
            seen.add(key); yield os.path.basename(f), dims, v, k, lam, D

def load_round_sets():
    """Cyclic sets from the rounds' sets.tsv files: (id, dims, v, k, lam, D)."""
    seen = set()
    pats = [MAIN + '/scratch/ideator/2026-11-15-*/sets.tsv', MAIN + '/scratch/ideator/2026-11-17-deeper/*/sets.tsv']
    for pat in pats:
        for f in glob.glob(pat):
            for l in open(f, encoding='utf-8', errors='replace'):
                c = l.rstrip('\n').split('\t')
                if len(c) < 3 or not c[0].startswith('N') or c[0] in seen: continue
                m = re.fullmatch(r'SDS\((\d+),(\d+),(-?\d+),\[(\d+)\]\)', c[1])
                if not m or not re.fullmatch(r'[+\-0]+', c[2]): continue
                v, k, lam = int(m[1]), int(m[2]), int(m[3])
                if len(c[2]) != v: continue
                seen.add(c[0])
                D = np.array([1 if ch == '+' else -1 if ch == '-' else 0 for ch in c[2]], dtype=np.int64)
                yield c[0] + ':' + os.path.basename(os.path.dirname(f)), [v], v, k, lam, D

def autocorr(D, E=None):
    """(D E*)(g) = sum_x D(x+g) E(x), exact (FFT, rounded, checked)."""
    if E is None: E = D
    r = np.fft.ifftn(np.fft.fftn(D) * np.conj(np.fft.fftn(E))).real
    R = np.rint(r).astype(np.int64); assert np.abs(r - R).max() < 1e-6
    return R

def is_sds(D, k, lam):
    if int((D != 0).sum()) != k or not set(np.unique(D)) <= {-1, 0, 1}: return False
    A = autocorr(D); n = k - lam
    exp = np.full(D.shape, lam, dtype=np.int64); exp[(0,) * D.ndim] += n
    return bool((A == exp).all())

def mult(D, t):
    """D^(t): (D^(t))(t x) = D(x)."""
    dims = D.shape; out = np.zeros_like(D)
    idx = np.indices(dims).reshape(len(dims), -1)
    tgt = tuple((idx[i] * t) % dims[i] for i in range(len(dims)))
    out[tgt] = D.reshape(-1)
    return out

def exponent(dims):
    e = 1
    for d in dims: e = e * d // gcd(e, d)
    return e

def Dp(e, p):
    """Decomposition group of p in (Z/e)^*: t = p^j mod (p-free part of e)."""
    ep = e
    while ep % p == 0: ep //= p
    us = [t for t in range(1, e) if gcd(t, e) == 1] if e > 1 else [1]
    if ep == 1: return set(us)
    pw = set(); x = 1 % ep
    while x not in pw: pw.add(x); x = x * p % ep
    return set(t for t in us if t % ep in pw)
