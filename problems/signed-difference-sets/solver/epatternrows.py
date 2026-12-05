"""Rows killed by the E-only end of C113's criterion (`MaEPatternCheck.lean`), written as Lean.

On a Ma quotient ZMod p × K (j = 1, fibres c < p^b, n' = n / p^(2b) > 0) the 0/1 pattern E has coset sums σ on K
with a support S that contains 0 after a translation, has |S| values t ∈ [1, p − 1] with Σ t (p − t) = (p − 1) n',
and meets (S2) (every difference y − x ≠ 0 of S recurs). The row dies when no such S exists (`supportsDead`).

`epatternrows.py check <id>...`: the certificate and the node counts of a mirror of the Lean check (`profileOk`,
`s2Ok`, `supportsDead` on `Indexed`'s numbering of ZMod 1 × Grp ks). `epatternrows.py controls`: the same check on
every `exists` row of `instances.csv`: none may be killed. `epatternrows.py write <id>...`: writes
`lean/SignedDifferenceSets/MaEPatternRows/Part01.lean`. Standard library only; nothing is written on import.
"""
import csv
import itertools
import math
import sys
import textwrap
from pathlib import Path

from macombrows import ma_pairs
from macosetcountrows import cert as c46_cert, ma_quotients, parse_key
from marows import is_prime_td, lst, map_ok, surj_cert, vp

ROOT = Path(__file__).resolve().parent.parent
PREFIX = "SignedDifferenceSets.MaEPatternRows"
CAP = 2 * 10 ** 6  # supports a run may list before it is cut (the kernel's budget)


class Count:
    supports = 0


# --- Mirror of MaEPatternCheck.lean -------------------------------------------------------------

def add_idx(ks):
    """`Indexed.addIdx (ZMod 1 × Grp ks)`: mixed radix, first factor most significant."""
    def add(a, b, ks=tuple(ks)):
        if len(ks) == 1:
            return (a + b) % ks[0]
        s = math.prod(ks[1:])
        return add(a % s, b % s, ks[1:]) + s * ((a // s + b // s) % ks[0])
    return add


def profile_ok(p, r, T):
    """Lean's `profileOk`."""
    if r == 0:
        return T == 0
    return any(profile_ok(p, r - 1, T - t * (p - t)) for t in range(1, p))


def s2_ok(add, L):
    """Lean's `s2Ok`."""
    return all(x == y or any(x2 != x and any(add(y2, x) == add(y, x2) for y2 in L) for x2 in L)
               for x in L for y in L)


def supports_dead(N, add, p, n1):
    """Lean's `supportsDead`; None when more than CAP supports would be listed."""
    for r in range(n1):
        if not profile_ok(p, r + 1, (p - 1) * n1):
            continue
        if math.comb(N - 1, r) > CAP:
            return None
        for l in itertools.combinations(range(1, N), r):
            Count.supports += 1
            if s2_ok(add, [0, *l]):
                return False
    return True


# --- Certificates -------------------------------------------------------------------------------

def certs(ms, k, lam, pairs):
    """Every E-only certificate (p, a maximal Ma quotient's K at j = 1) whose hypotheses hold; with its verdict."""
    n, v = k - lam, math.prod(ms)
    if n <= 0:
        return
    for p in sorted({t for t in range(2, n + 1) if n % t == 0 and is_prime_td(t)}):
        b = vp(n, p) // 2
        if v % p or b == 0 or (p, 1) not in pairs:
            continue
        n1 = n // p ** (2 * b)
        for si, _, d in ma_quotients(ms, p):
            x = c46_cert(ms, k, lam, p, 1, d, si, [0] * 6)
            ks, c = x["ks"], v // (p * math.prod(x["ks"]))
            if c >= p ** b or x["i"] is None:
                continue
            valid = (x["i"] > 0 and all((p ** x["i"] + 1) % t == 0 for t in ks)
                     and map_ok(ms, [p] + ks, x["A"]) and surj_cert(ms, [p] + ks, x["A"], x["P"])
                     and v % (p * math.prod(ks)) == 0)
            if not valid:
                continue
            Count.supports = 0
            dead = supports_dead(math.prod(ks), add_idx(ks), p, n1)
            yield dict(p=p, i=x["i"], b=b, n1=n1, ks=ks, A=x["A"], P=x["P"], c=c, dead=dead,
                       supports=Count.supports)


# --- Lean ---------------------------------------------------------------------------------------

def row_block(rid, ms, k, lam, x, key):
    v = math.prod(ms)
    group = " × ".join(f"ZMod {m}" for m in ms)
    lam_l = f"({lam})" if lam < 0 else str(lam)
    p, b, n1, ks, c = x["p"], x["b"], x["n1"], x["ks"], x["c"]
    nl = "\n"
    certt = (f"⟨{p}, {x['i']}, {b}, {n1}, {lst(ks)},{nl}"
             f"      {lst([lst(a) for a in x['A']])},{nl}"
             f"      {lst([lst(a) for a in x['P']])}⟩")
    text = (f"Open in Gordon's table (`{key}`). C113's E-only end on `ZMod {p} × Grp {lst(ks)}` (`p = {p}`, "
            f"`b = {b}`, fibres `c = {c} < p^b`, `n' = {n1}`): no support of a `0/1` pattern on `Grp {lst(ks)}` "
            f"has a size profile with `Σ t (p − t) = {(p - 1) * n1}` and meets (S2) ({x['supports']} supports "
            f"listed).")
    # no break inside a code span: protect its spaces while wrapping
    parts = text.split("`")
    text = "`".join(q.replace(" ", " ") if j % 2 else q for j, q in enumerate(parts))
    doc = textwrap.fill(text, 100).replace(" ", " ")
    ns = f"{PREFIX}.N{rid}"
    return f"""namespace {ns}

/-! ### N{rid}: no ({v}, {k}, {lam}) SDS in {group}

{doc}
-/

set_option maxRecDepth 100000 in
/-- N{rid}: no SDS ({v}, {k}, {lam}) in `{group}`. -/
theorem not_hasSDS : ¬ HasSDS ({group}) {k} {lam_l} :=
  EOnlyCert.not_hasSDS (w := ⟨{rid}, {lst(ms)}, {k}, {lam_l}⟩)
    (c := {certt}) (by decide +kernel) _

end {ns}
"""


def write_part(i, chunk):
    ids = textwrap.fill(f"No SDS for {', '.join(rid for rid, *_ in chunk)}: the E-only end of C113's criterion on a "
                        "Ma quotient, one certificate (`EOnlyCert`) per row, checked by `decide +kernel`. Generated "
                        "by `solver/epatternrows.py`.", 100)
    blocks = "\n".join(row_block(rid[1:], ms, k, lam, x, key) for rid, ms, k, lam, x, key in chunk)
    out = ROOT / "lean" / PREFIX.replace(".", "/")
    out.mkdir(parents=True, exist_ok=True)
    (out / f"Part{i:02d}.lean").write_text(f"""module

public import SignedDifferenceSets.MaEPatternCheck

/-!
# E-only kills (C113), part {i}

{ids}
-/

@[expose] public section

{blocks}""", encoding="utf-8", newline="\n")


def main(cmd, ids):
    pairs = ma_pairs()
    inst = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    if cmd == "controls":
        tried = cut = 0
        for r in inst.values():
            if r["status"] != "exists":
                continue
            v, k, lam, ms = parse_key(r["key"])
            for x in certs(ms, k, lam, pairs):
                if x["dead"] is None:
                    cut += 1
                    continue
                assert not x["dead"], ("exists row killed", r["id"], x)
                tried += 1
        print(f"controls: {tried} (exists row, quotient) checked, none killed; {cut} cut at {CAP} supports")
        return
    rows = []
    for rid in ids:
        v, k, lam, ms = parse_key(inst[rid]["key"])
        found = [x for x in certs(ms, k, lam, pairs) if x["dead"]]
        if not found:
            print(rid, inst[rid]["key"], "no certificate")
            continue
        x = min(found, key=lambda t: t["supports"])
        print(rid, inst[rid]["key"], inst[rid]["status"], f"p={x['p']} b={x['b']} n'={x['n1']} ks={x['ks']} "
              f"c={x['c']} i={x['i']} supports={x['supports']}")
        rows.append((rid, ms, k, lam, x, inst[rid]["key"]))
    if cmd == "write":
        write_part(1, rows)


# --- The full criterion (MaEPatternSearch.lean, MaEPatternFull.lean) ----------------------------

FULL_PREFIX = "SignedDifferenceSets.MaEPatternFullRows"


class FCount:
    rnodes = 0
    pnodes = 0


def lk(prs, i, dflt):
    """Lean's `lk`."""
    for j, a in prs:
        if j == i:
            return a
    return dflt


def max_marked(c, x):
    return c if (c - x) % 2 == 0 else c - 1


def corr(p, T, T2, d):
    """Lean's `corr`."""
    return sum(1 for x in T if (x + d) % p in T2)


def root_list(p, c, N, add, k, lam, s, t):
    """Every leaf of Lean's `rootGo` that meets `rootRel` (the complete root list for centre `t`)."""
    Q, A = k + lam * (p * c - 1), lam * (p * c)
    out = []

    def go(n, acc, left):
        FCount.rnodes += 1
        if n == 0:
            z = acc
            if (p * sum(z) == s and p * p * sum(x * x for x in z) == Q
                    and all(p * p * sum(z[i] * z[add(i, g)] for i in range(N)) == A for g in range(1, N))):
                out.append(list(z))
            return
        for v in range(-c, c + 1):
            w = p * p * (v - t) ** 2
            if not left < w:
                go(n - 1, acc + [v], left - w)
    go(N, [], Q - 2 * t * p * s + p * p * t * t * N)
    return out


def mterm(p, b, g, z, t):
    a = z - p ** (b - 1) * t
    return p * g(a) + t * (g(a + p ** b) - g(a))


def box_m(p, b, c, k, N, z, prs):
    """Lean's `boxM`."""
    for i, t in prs:
        a = z[i] - p ** (b - 1) * t
        if abs(a) > c or abs(a + p ** b) > c:
            return False
    return (sum(mterm(p, b, abs, z[i], lk(prs, i, 0)) for i in range(N)) <= k
            and k <= sum(mterm(p, b, lambda y: max_marked(c, y), z[i], lk(prs, i, 0)) for i in range(N)))


def ok_p(p, N, add, S, asg):
    """Lean's `okP`."""
    prs, Sm = list(zip(S, asg)), S[:len(asg)]
    for g in range(1, N):
        if all(add(i, g) not in S or (i in Sm and add(i, g) in Sm) for i in S):
            for d in range(1, p):
                if (sum(corr(p, lk(prs, i, []), lk(prs, add(i, g), []), d) for i in S)
                        != sum(corr(p, lk(prs, i, []), lk(prs, add(i, g), []), 0) for i in S)):
                    return False
    return True


def leaf_p(p, n1, S, asg):
    """Lean's `leafP`."""
    prs = list(zip(S, asg))
    return all(sum(corr(p, lk(prs, i, []), lk(prs, i, []), d) - len(lk(prs, i, [])) for i in S) == -n1
               for d in range(1, p))


def search_go(p, N, add, n1, S, sz, n, acc):
    """Lean's `searchGo` with `okP`, `leafP` and the choices `sublistsLen sz[q] (range p)`."""
    FCount.pnodes += 1
    if n == 0:
        return not leaf_p(p, n1, S, acc)
    for T in itertools.combinations(range(p), sz[len(acc)]):
        a2 = acc + [list(T)]
        if ok_p(p, N, add, S, a2) and not search_go(p, N, add, n1, S, sz, n - 1, a2):
            return False
    return True


def full_dead(p, b, c, k, lam, s, n1, N, add, t, roots):
    """Lean's `fullDead`."""
    if not set(map(tuple, root_list(p, c, N, add, k, lam, s, t))) <= set(map(tuple, roots)):
        return False
    for r in range(n1):
        for l in itertools.combinations(range(1, N), r):
            S = [0, *l]
            if not s2_ok(add, S):
                continue
            for sz in itertools.product(range(1, p), repeat=len(S)):
                if sum(x * (p - x) for x in sz) != (p - 1) * n1:
                    continue
                if not any(box_m(p, b, c, k, N, z, list(zip(S, sz))) for z in roots):
                    continue
                if not search_go(p, N, add, n1, S, list(sz), len(S), []):
                    return False
    return True


def full_certs(ms, k, lam, pairs):
    """Every full certificate (p, a maximal Ma quotient's K at j = 1, s > 0) whose hypotheses hold; with its
    verdict."""
    n, v = k - lam, math.prod(ms)
    if n <= 0 or math.isqrt(k + lam * (v - 1)) ** 2 != k + lam * (v - 1):
        return
    s = math.isqrt(k + lam * (v - 1))
    for x in certs(ms, k, lam, pairs):
        p, b, ks, c = x["p"], x["b"], x["ks"], x["c"]
        N, add = math.prod(ks), add_idx(ks)
        t = round(s / (p * N))
        FCount.rnodes = FCount.pnodes = 0
        roots = root_list(p, c, N, add, k, lam, s, t)
        rn = FCount.rnodes
        dead = full_dead(p, b, c, k, lam, s, x["n1"], N, add, t, roots)
        yield dict(x, s=s, t=t, roots=roots, dead=dead, rnodes=rn, pnodes=FCount.pnodes)


def full_block(rid, ms, k, lam, x, key):
    v = math.prod(ms)
    group = " × ".join(f"ZMod {m}" for m in ms)
    lam_l = f"({lam})" if lam < 0 else str(lam)
    p, b, n1, ks, c = x["p"], x["b"], x["n1"], x["ks"], x["c"]
    roots = "[" + ",\n    ".join(lst(z) for z in x["roots"]) + "]"
    text = (f"Open in Gordon's table (`{key}`). C113's full criterion on `ZMod {p} × Grp {lst(ks)}` (`p = {p}`, "
            f"`b = {b}`, fibres `c = {c} < p^b`, `n' = {n1}`, `s = {x['s']}`): {len(x['roots'])} roots `ζ` "
            f"(centre `t = {x['t']}`); for every support with (S2) and a size profile, every root fails the box "
            f"or C7, or no columns of those sizes meet (E1).")
    parts = text.split("`")
    text = "`".join(q.replace(" ", " ") if j % 2 else q for j, q in enumerate(parts))
    doc = textwrap.fill(text, 100).replace(" ", " ")
    ns = f"{FULL_PREFIX}.N{rid}"
    return f"""namespace {ns}

/-! ### N{rid}: no ({v}, {k}, {lam}) SDS in {group}

{doc}
-/

/-- N{rid}'s roots. -/
def roots : List (List ℤ) :=
  {roots}

set_option maxRecDepth 100000 in
/-- N{rid}: no SDS ({v}, {k}, {lam}) in `{group}`. -/
theorem not_hasSDS : ¬ HasSDS ({group}) {k} {lam_l} :=
  EPatternCert.not_hasSDS (w := ⟨{rid}, {lst(ms)}, {k}, {lam_l}⟩)
    (c := ⟨{p}, {x['i']}, {b}, {n1}, {lst(ks)},
      {lst([lst(a) for a in x['A']])},
      {lst([lst(a) for a in x['P']])},
      {x['s']}, {x['t']}, roots⟩) (by decide +kernel) _

end {ns}
"""


def write_full_part(i, chunk):
    ids = textwrap.fill(f"No SDS for {', '.join(rid for rid, *_ in chunk)}: C113's full criterion on a Ma quotient "
                        "(`j = 1`, `c < p^b`), one certificate (`EPatternCert`) per row, checked by "
                        "`decide +kernel`. Generated by `solver/epatternrows.py`.", 100)
    blocks = "\n".join(full_block(rid[1:], ms, k, lam, x, key) for rid, ms, k, lam, x, key in chunk)
    out = ROOT / "lean" / FULL_PREFIX.replace(".", "/")
    out.mkdir(parents=True, exist_ok=True)
    (out / f"Part{i:02d}.lean").write_text(f"""module

public import SignedDifferenceSets.MaEPatternFull

/-!
# C113 full-criterion kills, part {i}

{ids}
-/

@[expose] public section

{blocks}""", encoding="utf-8", newline="\n")


def split_block(rid, ms, k, lam, x, key, m):
    """A row as separate kernel checks: the root search, then slices of `m` supports per `r < n'`."""
    v = math.prod(ms)
    group = " × ".join(f"ZMod {q}" for q in ms)
    lam_l = f"({lam})" if lam < 0 else str(lam)
    p, b, n1, ks, c = x["p"], x["b"], x["n1"], x["ks"], x["c"]
    N = math.prod(ks)
    G = f"Grp {lst(ks)}"
    inst = f"letI := Grp.indexed {lst(ks)} (by decide)"
    args = f"(Indexed.size ({G})) (Indexed.addIdx ({G}))"
    roots = "[" + ",\n    ".join(lst(z) for z in x["roots"]) + "]"
    text = (f"Open in Gordon's table (`{key}`). C113's full criterion on `ZMod {p} × {G}` (`p = {p}`, "
            f"`b = {b}`, fibres `c = {c} < p^b`, `n' = {n1}`, `s = {x['s']}`): {len(x['roots'])} roots `ζ` "
            f"(centre `t = {x['t']}`); for every support with (S2) and a size profile, every root fails the box "
            f"or C7, or no columns of those sizes meet (E1). Checked in pieces: the root search, then slices of "
            f"{m} supports.")
    parts = text.split("`")
    text = "`".join(q.replace(" ", " ") if j % 2 else q for j, q in enumerate(parts))
    doc = textwrap.fill(text, 100).replace(" ", " ")
    ns = f"{FULL_PREFIX}.N{rid}"
    out = [f"""namespace {ns}

/-! ### N{rid}: no ({v}, {k}, {lam}) SDS in {group}

{doc}
-/

/-- N{rid}'s roots. -/
def roots : List (List ℤ) :=
  {roots}

set_option maxRecDepth 100000 in
theorem roots_done : ({inst}
    rootsDone {p} {c} {k} {lam_l} {x['s']} {args} {x['t']} roots) = true := by
  decide +kernel
"""]
    supps = []
    for r in range(n1):
        L = math.comb(N - 1, r)
        n = max(1, -(-L // m))
        for j in range(n):
            out.append(f"""
set_option maxRecDepth 100000 in
theorem slice_{r}_{j} : ({inst}
    suppSlice {p} {b} {c} {k} {n1} {args} roots {r} {j * m} {m}) = true := by
  decide +kernel
""")
        cases = ", ".join(f"slice_{r}_{j}" for j in range(n))
        out.append(f"""
set_option maxRecDepth 100000 in
theorem supps_{r} : ({inst}
    (List.sublistsLen {r} (List.range' 1 (Indexed.size ({G}) - 1))).all
      (suppBody {p} {b} {c} {k} {n1} {args} roots)) = true :=
  supps_of_slices {n} (by decide +kernel) fun j hj => by
    interval_cases j
    exacts [{cases}]
""")
        supps.append(f"supps_{r}")
    out.append(f"""
set_option maxRecDepth 100000 in
/-- N{rid}: no SDS ({v}, {k}, {lam}) in `{group}`. -/
theorem not_hasSDS : ¬ HasSDS ({group}) {k} {lam_l} :=
  EPatternCert.not_hasSDS (w := ⟨{rid}, {lst(ms)}, {k}, {lam_l}⟩)
    (c := ⟨{p}, {x['i']}, {b}, {n1}, {lst(ks)},
      {lst([lst(a) for a in x['A']])},
      {lst([lst(a) for a in x['P']])},
      {x['s']}, {x['t']}, roots⟩)
    (EPatternCert.kills_of (by decide +kernel) (by decide)
      (fullDead_of roots_done fun r hr => by
        interval_cases r
        exacts [{", ".join(supps)}])) _

end {ns}
""")
    return "".join(out)


def write_split_part(i, chunk, m):
    ids = textwrap.fill(f"No SDS for {', '.join(rid for rid, *_ in chunk)}: C113's full criterion on a Ma quotient "
                        "(`j = 1`, `c < p^b`), one certificate (`EPatternCert`) per row, checked in pieces by "
                        "`decide +kernel`. Generated by `solver/epatternrows.py`.", 100)
    blocks = "\n".join(split_block(rid[1:], ms, k, lam, x, key, m) for rid, ms, k, lam, x, key in chunk)
    out = ROOT / "lean" / FULL_PREFIX.replace(".", "/")
    out.mkdir(parents=True, exist_ok=True)
    (out / f"Part{i:02d}.lean").write_text(f"""module

public import SignedDifferenceSets.MaEPatternChunks

/-!
# C113 full-criterion kills, part {i}

{ids}
-/

@[expose] public section

open SignedDifferenceSets.MaEPattern

{blocks}""", encoding="utf-8", newline="\n")


def main_full(cmd, args):
    """`full-check <id>...`, `full-write <part> <id>...`, `full-controls`."""
    pairs = ma_pairs()
    inst = {r["id"]: r for r in csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8"))}
    if cmd == "full-controls":
        tried = 0
        for r in inst.values():
            if r["status"] != "exists":
                continue
            v, k, lam, ms = parse_key(r["key"])
            for x in full_certs(ms, k, lam, pairs):
                assert not x["dead"], ("exists row killed", r["id"])
                tried += 1
        print(f"full controls: {tried} (exists row, quotient) checked, none killed")
        return
    part = int(args[0]) if cmd in ("full-write", "full-split") else 0
    slice_m = int(args[1]) if cmd == "full-split" else 0
    ids = args[2:] if cmd == "full-split" else args[1:] if cmd == "full-write" else args
    rows = []
    for rid in ids:
        v, k, lam, ms = parse_key(inst[rid]["key"])
        found = [x for x in full_certs(ms, k, lam, pairs) if x["dead"]]
        if not found:
            print(rid, inst[rid]["key"], "no full certificate")
            continue
        x = min(found, key=lambda y: y["rnodes"] + 10 * y["pnodes"])
        print(rid, inst[rid]["key"], inst[rid]["status"], f"p={x['p']} b={x['b']} ks={x['ks']} c={x['c']} "
              f"s={x['s']} t={x['t']} roots={len(x['roots'])} root nodes={x['rnodes']} "
              f"pattern nodes={x['pnodes']}")
        rows.append((rid, ms, k, lam, x, inst[rid]["key"]))
    if cmd == "full-write":
        write_full_part(part, rows)
    if cmd == "full-split":
        write_split_part(part, rows, slice_m)


if __name__ == "__main__":
    if sys.argv[1].startswith("full"):
        main_full(sys.argv[1], sys.argv[2:])
    else:
        main(sys.argv[1], sys.argv[2:])
