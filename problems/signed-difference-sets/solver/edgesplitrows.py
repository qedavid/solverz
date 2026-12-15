"""G6 angle A (EdgeSplit.lean, R76): emit EdgeCert rows (E1 `EdgeCert.not_hasSDS_sq`, E3 `EdgeCert.not_hasSDS`).

A row on G = U x V at Ma's edge for p = 2 (4^a | k - lam, exp U = 2^j with j = u - a + 1, 2 self-conjugate mod
exp V): h = half of the factor carrying 2^j; one map G -> ZMod 2^j x Grp ks per kernel W (f(h) = 2^(j-1)), with its
kernel listed; the halving map reduces h's factor mod m/2. Every check of `EdgeCert.Ok` is mirrored here.
Usage: python edgesplitrows.py <part> <out.lean> <settle.tsv> <id>... (ids from ROWS). Standard library only.
"""
import itertools
import math
import sys
from collections import Counter

ROWS = {  # id: (ms, k, lam, halved-row theorem or None for E1, its module)
    "N321": ([2, 24], 24, 8), "N331": ([2, 24], 32, 16),
    "N5953": ([2, 2, 40], 96, 32), "N5956": ([4, 40], 96, 32),
    "N5974": ([2, 2, 40], 112, 48), "N5977": ([4, 40], 112, 48),
    "N8788": ([2, 2, 48], 80, 16), "N8792": ([4, 48], 80, 16),
    "N8810": ([2, 2, 48], 104, 40), "N8814": ([4, 48], 104, 40),
    "N8843": ([2, 2, 48], 120, 56), "N8847": ([4, 48], 120, 56),
    "N8986": ([2, 2, 48], 160, 96), "N8990": ([4, 48], 160, 96),
    "N16859": ([2, 2, 64], 76, 12), "N17519": ([2, 2, 64], 196, 132),
    "N27086": ([2, 2, 80], 80, 16), "N27090": ([4, 80], 80, 16),
    "N27493": ([2, 2, 80], 256, 192), "N27497": ([4, 80], 256, 192),
    "N33986": ([2, 176], 220, 76), "N34056": ([2, 176], 244, 100),
    "N48465": ([2, 208], 236, 92), "N48514": ([2, 208], 260, 116),
    # undecided rows outside the scope (settle-g6r-new.tsv)
    "N16867": ([4, 64], 76, 12), "N16881": ([2, 2, 64], 84, 20), "N16889": ([4, 64], 84, 20),
    "N17527": ([4, 64], 196, 132), "N27396": ([2, 160], 212, 68),
    "N40585": ([2, 192], 228, 84), "N40660": ([2, 192], 252, 108),
    "N52120": ([2, 216], 240, 96), "N52122": ([3, 6, 24], 240, 96), "N52127": ([6, 72], 240, 96),
    "N52180": ([2, 216], 264, 120), "N52182": ([3, 6, 24], 264, 120), "N52187": ([6, 72], 264, 120),
    "N21914": ([2, 144], 156, 12), "N21970": ([2, 144], 168, 24),
}
# E3: the halved row's Lean theorem (stated on the product type with its default instance) and module
HALVED = {
    "N21914": ("MaDividedRows.N4682.not_hasSDS", "SignedDifferenceSets.MaDividedRows.N4682", "N4682"),
    "N21970": ("MaDividedRows.N4692.not_hasSDS", "SignedDifferenceSets.MaDividedRows.N4692", "N4692"),
}
# E4c rows (BlockCert, EdgeBlocks.lean): k - lam = 4^a, U = Z_(2^j) x Z_2^r
BLOCK = {"N1835": ([2, 2, 24], 80, 16), "N3710": ([2, 2, 32], 104, 40), "N41239": ([2, 2, 2, 48], 368, 112),
         "N3680": ([2, 2, 32], 88, 24), "N40849": ([2, 2, 2, 48], 288, 32), "N41074": ([2, 2, 2, 48], 336, 80)}
NEW = {"N3680", "N40849", "N41074","N16867", "N16881", "N16889", "N17527", "N27396", "N40585", "N40660", "N52120", "N52122", "N52127",
       "N52180", "N52182", "N52187", "N21914", "N21970"}
NLC = chr(10)
MA_PAIRS_R = {2 ** a for a in range(8)}


def v2(x):
    e = 0
    while x % 2 == 0:
        x //= 2
        e += 1
    return e


def head(xs, d):
    return xs[0] if xs else d


def form_ok(n, as_, ms):
    if not ms:
        return True
    ok = (head(as_, 0) * ms[0]) % n == 0
    return ok if len(ms) == 1 else ok and form_ok(n, as_[1:], ms[1:])


def dot_l(ms, as_, xs):
    if not ms:
        return 0
    v = head(as_, 0) * head(xs, 0)
    return v if len(ms) == 1 else v + dot_l(ms[1:], as_[1:], xs[1:])


def map_ok(ms, ds, A):
    if not ds:
        return True
    ok = form_ok(ds[0], head(A, []), ms)
    return ok if len(ds) == 1 else ok and map_ok(ms, ds[1:], A[1:])


def eval_map(ms, xs, ds, A):
    if not ds:
        return []
    v = [dot_l(ms, head(A, []), xs)]
    return v if len(ds) == 1 else v + eval_map(ms, xs, ds[1:], A[1:])


def mod_eqs(ds, xs, ys):
    if not ds:
        return True
    ok = head(xs, 0) % ds[0] == head(ys, 0) % ds[0]
    return ok if len(ds) == 1 else ok and mod_eqs(ds[1:], xs[1:], ys[1:])


def unit_l(t):
    return [0] * t + [1]


def surj_cert(ms, ds, A, P):
    return all(mod_eqs(ds, eval_map(ms, P[t] if t < len(P) else [], ds, A), unit_l(t)) for t in range(len(ds)))


def red(ms, xs):
    return tuple((xs[t] if t < len(xs) else 0) % m for t, m in enumerate(ms))


def add(ms, x, y):
    return tuple((a + b) % m for a, b, m in zip(x, y, ms))


def cert(ms, k, lam):
    v, n = math.prod(ms), k - lam
    a = v2(n) // 2
    u = sum(v2(m) for m in ms)
    j = max(v2(m) for m in ms)
    assert a >= 1 and j == u - a + 1, (ms, k, lam, a, u, j)
    tops = [t for t, m in enumerate(ms) if v2(m) == j]
    top = tops[-1]
    r, c = 2 ** (j - 1), 2 ** (a - 1)
    assert r in MA_PAIRS_R and 2 ** u == c * 2 ** j
    odd = [(t, m >> v2(m)) for t, m in enumerate(ms) if m >> v2(m) > 1]
    ks = [o for _, o in odd] or [1]
    i = next(i for i in range(1, 200) if all((2 ** i + 1) % d == 0 for d in ks))
    ds = [2 * r] + ks
    h = [0] * len(ms)
    h[top] = ms[top] // 2
    elems = list(itertools.product(*[range(m) for m in ms]))
    vproj = [unit_l(t) for t, _ in odd] if odd else [[]]
    maps, seen = [], set()
    for coeffs in itertools.product(*[range(2 * r) for _ in ms]):
        f = list(coeffs)
        A = [f] + vproj
        if not map_ok(ms, ds, A) or not mod_eqs(ds, eval_map(ms, h, ds, A), [r]):
            continue
        ker = [list(x) for x in elems if mod_eqs(ds, eval_map(ms, list(x), ds, A), [])]
        kset = frozenset(tuple(x) for x in ker)
        if len(ker) != c or kset in seen:
            continue
        P = []
        for t in range(len(ds)):
            P.append(next(list(x) for x in elems if mod_eqs(ds, eval_map(ms, list(x), ds, A), unit_l(t))))
        assert surj_cert(ms, ds, A, P)
        seen.add(kset)
        maps.append((A, P, ker))
    assert len(maps) == c, (ms, len(maps), c)
    hh = red(ms, h)
    m1 = Counter([red(ms, x) for _, _, L in maps for x in L] + [hh] * c)
    m2 = Counter([add(ms, red(ms, x), hh) for _, _, L in maps for x in L] + [red(ms, [])] * c)
    assert m1 == m2, "A1 fails"
    ms2 = list(ms)
    ms2[top] //= 2
    B = [unit_l(t) for t in range(len(ms))]
    Q = [unit_l(t) for t in range(len(ms))]
    assert map_ok(ms, ms2, B) and surj_cert(ms, ms2, B, Q) and mod_eqs(ms2, eval_map(ms, h, ms2, B), [])
    assert (k + lam) % 4 == 0 and lam % 2 == 0 and n % 4 ** a == 0 and 2 ** a == 2 * c
    assert v == c * 2 * r * math.prod(ks) and v == 2 * math.prod(ms2)
    k2, lam2 = (k + lam) // 4, lam // 2
    e1 = k2 * k2 < k2 + lam2 * (math.prod(ms2) - 1)
    return dict(r=r, i=i, b=a, ks=ks, h=h, maps=maps, ms2=ms2, k2=k2, lam2=lam2, B=B, Q=Q, e1=e1, c=c, j=j)


def lst(x):
    return "[" + ", ".join(lst(y) if isinstance(y, list) else str(y) for y in x) + "]"


def wrap(items, indent, first, width=100):
    """`[a, b, …]` with items broken over lines of at most `width` characters; `first`: the opening column."""
    out, line, col = [], "[", first + 1
    for t, it in enumerate(items):
        piece = it + ("," if t < len(items) - 1 else "]")
        if col + len(piece) + 1 > width and line not in ("[", ""):
            out.append(line.rstrip())
            line, col = " " * indent, indent
        line += piece + " "
        col += len(piece) + 1
    out.append(line.rstrip() if items else "[]")
    return NLC.join(out)


def lean_row(rid, ms, k, lam, C):
    ind = 8
    maps = []
    for A, P, L in C["maps"]:
        maps.append(f"      ⟨{lst(A)}, {lst(P)}," + NLC + " " * ind + wrap([lst(x) for x in L], ind + 1, ind) + "⟩")
    cert_ = (f"⟨{C['r']}, {C['i']}, {C['b']}, {lst(C['ks'])}, {lst(C['h'])}," + NLC + "      [" + NLC +
             ("," + NLC).join(maps) + "]," + NLC +
             f"      {lst(C['ms2'])}, {C['k2']}, {C['lam2']}, {lst(C['B'])}, {lst(C['Q'])}⟩")
    num = rid[1:]
    head_ = (f"theorem n{num}_not_hasSDS (inst : Fintype (Grp {lst(ms)})) :" + NLC +
             f"    ¬ @HasSDS (Grp {lst(ms)}) _ inst {k} {lam} :=")
    v2_ = math.prod(C["ms2"])
    if rid in HALVED:
        thm, _, hid = HALVED[rid]
        doc = (f"/-- {rid}: edge splitting (j = {C['j']}, m = {C['c']}); the halved row {hid}" + NLC +
               f"SDS({v2_},{C['k2']},{C['lam2']},{lst(C['ms2'])}) has no SDS (E3). -/")
        body = (f"  EdgeCert.not_hasSDS (w := ⟨{num}, {lst(ms)}, {k}, {lam}⟩)" + NLC + f"    (c := {cert_})" + NLC +
                f"    (by decide +kernel) inferInstance {thm} inst")
    else:
        assert C["e1"], rid
        doc = (f"/-- {rid}: edge splitting (j = {C['j']}, m = {C['c']}); the halved row" + NLC +
               f"({v2_}, {C['k2']}, {C['lam2']}) has `k'² < k' + λ'(v' − 1)` (E1). -/")
        body = (f"  EdgeCert.not_hasSDS_sq (w := ⟨{num}, {lst(ms)}, {k}, {lam}⟩)" + NLC + f"    (c := {cert_})" +
                NLC + "    (by decide +kernel) (by decide) (by decide) inst")
    return doc + NLC + head_ + NLC + body + NLC


def block_cert(ms, k, lam):
    """The E4c data: the edge certificate, chi onto Z_(m_top / 2) and its kernel S."""
    C = cert(ms, k, lam)
    n, v = C["c"], math.prod(ms)
    assert k - lam == 4 ** C["b"]
    top = max(range(len(ms)), key=lambda t: (v2(ms[t]), t))
    assert all(m == 2 for t, m in enumerate(ms) if t != top)
    msH = [ms[top] // 2]
    Cf = [unit_l(top)]
    R = [unit_l(top)]
    assert map_ok(ms, msH, Cf) and surj_cert(ms, msH, Cf, R) and v == 2 * n * math.prod(msH)
    elems = list(itertools.product(*[range(m) for m in ms]))
    S = [list(x) for x in elems if mod_eqs(msH, eval_map(ms, list(x), msH, Cf), [])]
    assert len(S) == 2 * n
    hh = red(ms, C["h"])
    for _, _, L in C["maps"]:
        assert Counter(red(ms, x) for x in S) == Counter([red(ms, x) for x in L] + [add(ms, red(ms, x), hh) for x in L])
    assert (math.prod(msH) - n) * (k + lam * (2 * n - 1)) < k + lam * (v - 1)
    return C, msH, Cf, R, S


def lean_block_row(rid, ms, k, lam):
    C, msH, Cf, R, S = block_cert(ms, k, lam)
    ind = 8
    maps = []
    for A, P, L in C["maps"]:
        maps.append(f"      ⟨{lst(A)}, {lst(P)}," + NLC + " " * ind + wrap([lst(x) for x in L], ind + 1, ind) + "⟩")
    ecert = (f"⟨{C['r']}, {C['i']}, {C['b']}, {lst(C['ks'])}, {lst(C['h'])}," + NLC + "      [" + NLC +
             ("," + NLC).join(maps) + "]," + NLC +
             f"      {lst(C['ms2'])}, {C['k2']}, {C['lam2']}," + NLC + f"      {lst(C['B'])}, {lst(C['Q'])}⟩")
    num = rid[1:]
    v, n = math.prod(ms), C["c"]
    doc = (f"/-- {rid}: E4c (j = {C['j']}, m = {n}, n = 4^{C['b']}); the coset sums on `Z_{msH[0]}` vanish" + NLC +
           f"on {n} cells:" + NLC + f"`{k} + {lam}·{v - 1} > ({msH[0]} − {n})·({k} + {lam}·{2 * n - 1})`. -/")
    head_ = (f"theorem n{num}_not_hasSDS (inst : Fintype (Grp {lst(ms)})) :" + NLC +
             f"    ¬ @HasSDS (Grp {lst(ms)}) _ inst {k} {lam} :=")
    body = (f"  BlockCert.not_hasSDS (w := ⟨{num}, {lst(ms)}, {k}, {lam}⟩)" + NLC +
            f"    (c := ⟨{ecert}," + NLC + f"      {lst(msH)}, {lst(Cf)}, {lst(R)}," + NLC + "      " +
            wrap([lst(x) for x in S], 7, 6) + "⟩)" + NLC + "    (by decide +kernel) inst")
    return doc + NLC + head_ + NLC + body + NLC


def main_block():
    part, out, settle, settle_new, ids = sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], sys.argv[6:]
    blocks = [lean_block_row(rid, *BLOCK[rid]) for rid in ids]
    text = f"""module

public import SignedDifferenceSets.EdgeBlocks

/-!
# G6 angle A rows: E4c (part {part})

{len(ids)} rows at Ma's edge with `k − λ = 4^a` and Sylow 2-subgroup `Z_(2^j) × Z_2^r` (R76): the
blocks of `D − D(· + h)` are `m` cosets of one subgroup where the coset sums vanish, against
Cauchy–Schwarz (`BlockCert`). Generated by `solver/edgesplitrows.py --block`.
-/

@[expose] public section

namespace SignedDifferenceSets.EdgeSplitRows

set_option maxRecDepth 100000

{NLC.join(blocks)}
end SignedDifferenceSets.EdgeSplitRows
"""
    open(out, "w", encoding="utf-8", newline=NLC).write(text)
    for rid in ids:
        dest = settle_new if rid in NEW else settle
        with open(dest, "a", encoding="utf-8", newline=NLC) as fh:
            ev = ("G6 angle A (R76): edge splitting, E4c (block lemma on each of the cyclic quotients, the blocks are "
                  "cosets of one subgroup where the coset sums vanish, Cauchy-Schwarz); "
                  f"lean/SignedDifferenceSets/EdgeSplitRows/Part{part}.lean")
            fh.write(chr(9).join([rid, "none", ev, f"SignedDifferenceSets.EdgeSplitRows.n{rid[1:]}_not_hasSDS"]) + NLC)


def main():
    part, out, settle, ids = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4:]
    blocks, lines, imports = [], [], {"SignedDifferenceSets.EdgeSplit"}
    for rid in ids:
        ms, k, lam = ROWS[rid]
        C = cert(ms, k, lam)
        blocks.append(lean_row(rid, ms, k, lam, C))
        rule = "E3, halved row " + HALVED[rid][2] + " none by Lean" if rid in HALVED else "E1, 2|s| > k + λ"
        if rid in HALVED:
            imports.add(HALVED[rid][1])
        lines.append(f"{rid}\tnone\tG6 angle A (R76): edge splitting, Ma's step summed over the {C['c']} cyclic "
                     f"quotients ZMod {2 * C['r']} x V through h, then halving; {rule}; "
                     f"lean/SignedDifferenceSets/EdgeSplitRows/Part{part}.lean\t"
                     f"SignedDifferenceSets.EdgeSplitRows.n{rid[1:]}_not_hasSDS\n")
    imp = "".join(f"public import {m}\n" for m in sorted(imports))
    text = f"""module

{imp}
/-!
# G6 angle A rows: edge splitting (part {part})

{len(ids)} rows at Ma's edge for a non-cyclic Sylow 2-subgroup (R76): `EdgeCert` with E1 (the
halved row breaks `k'² ≥ k' + λ'(v' − 1)`) or E3 (the halved row is a Lean theorem). Generated by
`solver/edgesplitrows.py`.
-/

@[expose] public section

namespace SignedDifferenceSets.EdgeSplitRows

set_option maxRecDepth 100000

{chr(10).join(blocks)}
end SignedDifferenceSets.EdgeSplitRows
"""
    open(out, "w", encoding="utf-8", newline="\n").write(text)
    with open(settle, "a", encoding="utf-8", newline="\n") as fh:
        fh.writelines(lines)


if __name__ == "__main__":
    if sys.argv[1] == "--block":
        main_block()
    else:
        main()
