"""Cross-check test_sets.py's admissible count (2933 (set,t) pairs, 0 failures) with the independent M of brute.py,
and an exact integer (non-FFT) multiplier test. Also counts pairs where n1 = 1 (t arbitrary unit)."""
import glob, json, math, re, itertools, sys
import numpy as np
from brute import m_ok, pf, ispow, selfconj
ROOT = "F:/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets"

def sets():
    for path in glob.glob(ROOT + "/objects/O*.txt"):
        lines = open(path).read().split("\n"); hdr = lines[0]
        mods = [int(x) for x in hdr.split()[0][1:].split("xC")]
        v, k, lam = map(int, re.search(r"\((\d+),(\d+),(-?\d+)\)", hdr).groups())
        D = {}
        for ln in lines[1:]:
            if ln.strip():
                *c, s = ln.split(); D[tuple(int(x) for x in c)] = 1 if s == "+" else -1
        yield path[-12:], mods, v, k, lam, D
    js = json.load(open(ROOT + "/scratch/johnson/raw/data/sds-2026-11-v1.1/sets.json"))
    for key, rec in js["sets"].items():
        m = re.fullmatch(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)", key)
        D = {tuple(x): 1 for x in rec["P"]}; D.update({tuple(x): -1 for x in rec["N"]})
        yield key, [int(x) for x in m[4].split(",")], int(m[1]), int(m[2]), int(m[3]), D

pairs = {"T1": 0, "T1p": 0}; fails = []; hit = set(); n1one = 0; T1p_only = 0
for name, mods, v, k, lam, D in sets():
    n = k - lam
    if n <= 0 or v == 1 or math.gcd(v, n) != 1: continue
    e = math.lcm(*mods); vq = set(pf(v)); f = pf(n)
    Dset = set(D.items())
    for t in range(2, e):
        if math.gcd(t, v) != 1: continue
        adm = {}
        for mode in ("T1", "T1p"):
            goodp = [p for p in f if ispow(t, p, e) or (mode == "T1p" and selfconj(p, e))]
            adm[mode] = [math.prod(p ** x for p, x in zip(goodp, ex))
                         for ex in itertools.product(*[range(f[p] + 1) for p in goodp])
                         if m_ok(n // math.prod(p ** x for p, x in zip(goodp, ex)), vq)]
        if not adm["T1p"]: continue
        if adm["T1p"] and not adm["T1"]: T1p_only += 1
        if 1 in adm["T1"]: n1one += 1
        # exact test: D^(t) = [g] D  <=>  {(t x + g, s)} = {(t x, s)} shifted; find g from one element
        Dt = {tuple(t * a % q for a, q in zip(x, mods)): s for x, s in D.items()}
        x0, s0 = next(iter(D.items()))
        ok = False
        for y, sy in Dt.items():
            if sy != s0: continue
            g = tuple((yy - xx) % q for yy, xx, q in zip(y, x0, mods))  # candidate: Dt(x + g) = D(x)
            if all(Dt.get(tuple((a + b) % q for a, b, q in zip(x, g, mods))) == s for x, s in D.items()):
                ok = True; break
        for mode in ("T1", "T1p"):
            if adm[mode]:
                pairs[mode] += 1; hit.add(name)
                if not ok: fails.append((name, mode, t, adm[mode]))
print("pairs", pairs, "sets", len(hit), "T1p-only pairs", T1p_only, "pairs with n1 = 1 admissible", n1one)
print("failures", len(fails), fails[:10])
