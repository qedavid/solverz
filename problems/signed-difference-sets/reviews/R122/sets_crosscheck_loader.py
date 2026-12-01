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

