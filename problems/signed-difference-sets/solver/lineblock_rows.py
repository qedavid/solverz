"""Rows for S8's line blocks on Z_q^2 x V (LineBlocks.lean): one part file per group of rows.

A row (v, k, lam, ms) with k - lam = q^2, q an odd prime dividing exactly two factors of ms once, V the
q'-part. The classes are the q + 1 lines through 0 of U = (Z_q)^2 (r = 1, from `fibreblock_rows`),
rho = the V-forms, i the least exponent with q^i = -1 on V. `excluded` mirrors LineBlocks.excluded
(the Lean check decides it again). Usage: python lineblock_rows.py <out dir> <part> <id:key> ...
"""
import math
import os
import re
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fibreblock_rows import class_entries, rho_pre, lean_list  # noqa: E402


def parse(key):
    m = re.match(r"SDS\((\d+),(\d+),(\d+),\[([\d,]+)\]\)", key)
    return int(m[1]), int(m[2]), int(m[3]), [int(x) for x in m[4].split(",")]


def even_ind(x):
    return 1 if x % 2 == 0 else 0


def own_ok(q, kc, d, e):
    a, b = d + e * (1 - q), d + e
    return abs(a) <= q and abs(b) <= q and abs(a) + (q - 1) * abs(b) <= kc and \
        even_ind(a) + (q - 1) * even_ind(b) <= q * q - kc


def type_ok(q, d, a, b):
    r = a + b
    kc = d * d + (q - 1) * r
    if r > q + 1 or kc > q * q or (d + a - b) % q:
        return False
    if r < q + 1 and not (abs(d) <= q and q * abs(d) <= kc and q * even_ind(d) <= q * q - kc):
        return False
    if a > 0 and not own_ok(q, kc, d, 1):
        return False
    if b > 0 and not own_ok(q, kc, d, -1):
        return False
    return True


def rset(q, d):
    return [a + b for a in range(q + 2) for b in range(q + 2) if type_ok(q, d, a, b)]


def reach(R, m, n):
    if m == 0:
        return n == 0
    return any(r <= n and reach(R, m - 1, n - r) for r in R)


def excluded(q, c, k):
    for i in range(2 * q + 3):
        t = i - (q + 1)
        for e in (1, -1):
            if k == q * q + c * t * t + 2 * e * t:
                if any(reach(rset(q, t), c - 1, q + 1 - r0) for r0 in rset(q, t + e)):
                    return False
    return True


def setup(ms, q):
    """U-forms (one per factor divisible by q), V-forms and V's moduli."""
    uf, vf = [], []
    for g, m in enumerate(ms):
        e = [0] * len(ms)
        e[g] = 1
        if m % q == 0:
            assert m % (q * q) != 0
            uf.append((e, q))
            if m // q > 1:
                vf.append((e, m // q))
        else:
            vf.append((e, m))
    assert len(uf) == 2
    return uf, vf


def selfconj_exp(q, vmods):
    ex = math.lcm(*vmods)
    for i in range(1, ex + 1):
        if (pow(q, i, ex) + 1) % ex == 0:
            return i
    raise ValueError("q not self-conjugate on V")


def zname(ms):
    return " × ".join(f"ZMod {m}" for m in ms)


def row_lean(rid, key):
    v, k, lam, ms = parse(key)
    q = math.isqrt(k - lam)
    assert q * q == k - lam and q % 2 == 1
    uf, vf = setup(ms, q)
    vmods = [m for _, m in vf]
    c = math.prod(vmods)
    assert v == q * q * c and math.gcd(q, c) == 1 and c >= 2
    assert excluded(q, c, k), rid
    i = selfconj_exp(q, vmods)
    ent = class_entries(ms, uf, vf, q)
    assert len(ent) == q + 1 and all(r == 1 for r, _, _ in ent)
    dl = [f"/-- The {q + 1} classes. -/", f"def data : Fin {q + 1} → FibreBlock.ClsData := !["]
    for n, (r, form, pre) in enumerate(ent):
        A = lean_list([lean_list(form)] + [lean_list(f) for f, _ in vf])
        P = lean_list([lean_list(x) for x in pre])
        sep = "," if n + 1 < len(ent) else "]"
        one = f"  ⟨{r}, {A}, {P}⟩{sep}"
        dl += [one] if len(one) <= 100 else [f"  ⟨{r}, {A},", f"    {P}⟩{sep}"]
    data = "\n".join(dl)
    vA = lean_list([lean_list(f) for f, _ in vf])
    Pr = lean_list([lean_list(x) for x in rho_pre(ms, vf)])
    vl = lean_list(vmods)
    out = [f"/-! ### {rid}: no ({v}, {k}, {lam}) SDS in {zname(ms)} -/", "",
           f"namespace {rid}", "", data, "",
           f"/-- The classes pass their checks. -/",
           "theorem ok :",
           f"    ∀ j, (data j).Ok {lean_list(ms)} {vmods[0]} {lean_list(vmods[1:])} {vA} {q} := by",
           "  decide +kernel", "",
           f"/-- {rid}: no SDS ({v}, {k}, {lam}) in `{zname(ms)}`. -/",
           f"theorem not_hasSDS : ¬ HasSDS ({zname(ms)}) {k} {lam} := by",
           f"  have : Fact (Nat.Prime {q}) := ⟨by norm_num⟩",
           f"  exact not_hasSDS_data (ms := {lean_list(ms)}) (q := {q}) (i := {i}) (c := {c})",
           f"    (by norm_num) data {vA}",
           f"    {Pr}",
           "    (by decide) (by decide) ok (by decide) (by norm_num) (by norm_num)",
           f"    (by decide) (by decide +kernel) (by rw [Grp.card_eq]; rfl) (by rw [Grp.card_eq]; rfl)",
           f"    (Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)) (by norm_num) (by decide +kernel)",
           "", f"end {rid}", ""]
    return "\n".join(out), (rid, v, k, lam, ms, q, c, vl)


def part_file(part, rows):
    bodies, metas = [], []
    for rid, key in rows:
        b, m = row_lean(rid, key)
        bodies.append(b)
        metas.append(m)
    idl, cur = [], ""
    for m in metas:
        piece = m[0] + ", "
        if len(cur) + len(piece) > 99:
            idl.append(cur.rstrip())
            cur = ""
        cur += piece
    idl.append(cur.rstrip(", ") + ".")
    head = ["module", "", "public import SignedDifferenceSets.LineBlocks", "",
            "/-!", f"# S8 rows, part {part}", ""] + idl + ["",
            "Each row: the `q + 1` lines through `0` of `U = (ZMod q)²` as classes (`r = 1`), `ρ` onto",
            "`V`, `q` self-conjugate on `V`, the bracket `q² [y = 0]` on `ker ρ` and `excluded q |V| k`",
            "(`decide +kernel`); `LineBlocks.not_hasSDS_data`. Generated by `solver/lineblock_rows.py`.",
            "-/", "", "@[expose] public section", "",
            f"namespace SignedDifferenceSets.LineBlockRows.{part}", "",
            "open LineBlocks", ""]
    tail = [f"end SignedDifferenceSets.LineBlockRows.{part}", ""]
    return "\n".join(head) + "\n" + "\n".join(bodies) + "\n".join(tail)


if __name__ == "__main__":
    outdir, part = sys.argv[1], sys.argv[2]
    rows = [a.split(":", 1) for a in sys.argv[3:]]
    os.makedirs(outdir, exist_ok=True)
    open(os.path.join(outdir, part + ".lean"), "w", encoding="utf-8").write(part_file(part, rows))
