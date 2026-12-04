"""Check the fold DS(v,k,lam) in Z2 x H => ternary X on H with XX* = n = k - lam (an SDS(H, n, 0)) on every known
DS of ds.json with v <= VMAX that has a Z2 direct summand (an invariant factor d = 2 mod 4), every set listed."""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(HERE))
from dsstream import DS_JSON  # noqa: E402
from common import invariant_factors  # noqa: E402
import math  # noqa: E402

VMAX = 3000
KEY = re.compile(r'^"(DS\((\d+),(\d+),(\d+),\[([\d, ]+)\]\))"\s*:\s*\{')


def entries():
    cur, buf = None, []
    for line in open(DS_JSON, encoding="utf-8"):
        m = KEY.match(line)
        if m:
            if cur:
                yield cur, buf
            v = int(m[2])
            ms = [int(x) for x in m[5].replace(" ", "").split(",")]
            cur = (m[1], v, int(m[3]), int(m[4]), ms) if v <= VMAX and any(d % 4 == 2 for d in ms) else None
            buf = []
        elif cur:
            buf.append(line)
    if cur:
        yield cur, buf


def autocorr(X, mods):
    keys, auto = list(X), {}
    for a in keys:
        for b in keys:
            g = tuple((bb - aa) % d for aa, bb, d in zip(a, b, mods))
            auto[g] = auto.get(g, 0) + X[a] * X[b]
    return auto


def ordered_factorizations(v, width, lows):
    if width == 1:
        if v >= lows[0]:
            yield [v]
        return
    for d in range(max(lows[0], 2), v + 1):
        if v % d == 0:
            for rest in ordered_factorizations(v // d, width - 1, lows[1:]):
                yield [d] + rest


def coord_candidates(ms, D):
    """Coordinate moduli the set may use (ds.json mixes invariant, primary and other decompositions): every ordered
    factorization of v with each modulus above that coordinate's largest value and the same group as ms."""
    width = len(D[0])
    if width == len(ms):
        yield ms
    lows = [max(x[j] for x in D) + 1 for j in range(width)]
    target = invariant_factors(ms)
    for f in ordered_factorizations(math.prod(ms), width, lows):
        if f != ms and invariant_factors(f) == target:
            yield f


def check(v, k, lam, ms, D):
    """Returns 'ok' or 'skip' (coordinates do not give a DS: format not understood); raises on a failed fold."""
    for mods in coord_candidates(ms, D):
        zero = tuple(0 for _ in mods)
        A = autocorr({tuple(x): 1 for x in D}, mods)
        if len(D) == k and len(A) == v and all(A[g] == (k if g == zero else lam) for g in A):
            break
    else:
        return "skip"
    # a coordinate Z_d with d = 2 mod 4 splits off Z2 by CRT (x -> x mod 2, x mod d/2); d = 2 is the plain case
    i = next(j for j, d in enumerate(mods) if d % 4 == 2)
    hm = mods[:i] + [mods[i] // 2] + mods[i + 1:]
    sign = lambda x: -1 if x[i] % 2 else 1  # noqa: E731
    proj = lambda x: tuple(x[j] % hm[j] for j in range(len(mods)))  # noqa: E731
    X = {}
    for x in D:
        X[proj(x)] = X.get(proj(x), 0) + sign(x)
    X = {h: c for h, c in X.items() if c}
    assert all(abs(c) == 1 for c in X.values()), "not ternary"
    n = k - lam
    assert len(X) == n, ("support", len(X), n)
    z = tuple(0 for _ in hm)
    assert all(c == (n if g == z else 0) for g, c in autocorr(X, hm).items()), "autocorrelation"
    return "ok"


import collections  # noqa: E402
cnt, res = 0, collections.Counter()
for (key, v, k, lam, ms), buf in entries():
    txt = "".join(buf).rstrip().rstrip(",").rstrip()
    body = json.loads("{" + txt) if txt.endswith("}") else json.loads("{" + txt + "}")
    for D in body.get("sets", []):
        res[check(v, k, lam, ms, D)] += 1
    cnt += 1
print(f"entries with a Z2 summand, v <= {VMAX}: {cnt}; sets: {dict(res)} (ok = DS verified, folded, ternary, XX* = n)")
