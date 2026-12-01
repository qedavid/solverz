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


if __name__ == "__main__":
    main(sys.argv[1], sys.argv[2:])
