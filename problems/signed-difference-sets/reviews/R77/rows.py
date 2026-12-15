"""Refuter's own loader for the G3 review (independent of scratch/ideator/g3)."""
import csv, re, math, os, ctypes
ROOT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"
try:
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(), 0x00004000)
except Exception:
    pass

def fac(n):
    out, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1; n //= d
        d += 1
    if n > 1: out[n] = out.get(n, 0) + 1
    return out

def parse(key):
    m = re.fullmatch(r'SDS\((\d+),(\d+),(-?\d+),\[([0-9, ]+)\]\)', key)
    return int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(',')]

def rows():
    with open(ROOT + '/instances.csv', encoding='utf-8') as f:
        for r in csv.DictReader(f):
            v, k, lam, inv = parse(r['key'])
            yield r['id'], r['status'], v, k, lam, inv

def shape_primes(v, k, lam, inv):
    """primes p with p || n, p | v, Sylow-p(G) = Z_p, v > p"""
    n = k - lam
    if n <= 0: return []
    out = []
    for p, e in fac(n).items():
        if e != 1 or v % p or v == p: continue
        if v % (p * p) == 0: continue          # Sylow-p of order >= p^2
        out.append(p)
    return out

def vpart(inv, p):
    w = [f // p if f % p == 0 else f for f in inv]
    return sorted(f for f in w if f > 1)
