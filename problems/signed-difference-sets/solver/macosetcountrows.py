"""Rows killed by coset-type counts on a Ma quotient (I24, level 0), written as Lean.

`macosetcountrows.py [ids...]`: reads P16's kills (`scratch/p16/kills_final.tsv`: rows with an exact certificate, not
pending elsewhere), the quotient of each (`scratch/p16/ct_*.out`: `KILL p j [d…] si<f> t0 lp`, H = ZMod (p^j) × K with K
the d's > 1, ZMod (p^j) from factor f) and its Farkas weights (`scratch/p16/cert_all.out`: (w0, w1, w2, w3, wA, wM) on
(1, Σy, (Σy)², Σy², Σ|y|, −Σ maxMarked)); then the rows certified only with the defect cut (types with
p Σy² − (Σy)² > p Q0 − Q1 dropped; `scratch/p16/lean/cert_cut.out`: `id OK p j [d…] si [w…]`, from `certify_cut.py`).
Builds `MaCosetCert` (forms and preimages as `macountrows.py`), checks it with a mirror of `MaCosetCert.Kills`
(including `typesOk`), checks that no `exists` row of `instances.csv` is killed by any of the weights on any of its
maximal Ma quotients (±s), and writes `lean/SignedDifferenceSets/MaCosetCountRows/Part<i>.lean` (13 rows each, one
namespace `MaCosetCountRows.N<id>` per row) and the settle list `scratch/p16/settle-i24.tsv`. Standard library only;
nothing is written on import.
"""
import csv
import itertools
import math
import re
import sys
import textwrap
from pathlib import Path

from answer import write_module
from macombrows import ma_pairs
from marows import conj_exp, crt, is_prime_td, lst, map_ok, surj_cert, vp

ROOT = Path(__file__).resolve().parent.parent
P16 = ROOT / "scratch" / "p16"
TSV = P16 / "settle-i24.tsv"
PREFIX = "SignedDifferenceSets.MaCosetCountRows"
KEY = re.compile(r"SDS\((\d+),(\d+),(-?\d+),\[([\d,]+)\]\)")
KILL = re.compile(r"^(N\d+) \S+ \w+ KILL (\d+) (\d+) \[([\d, ]+)\] si(\d+) t(\d+) (lp|ilp)\s*$")
CUT = re.compile(r"^(N\d+) OK (\d+) (\d+) \[([\d, ]+)\] (\d+) \[([-\d, ]+)\]$")
CERT = re.compile(r"^(N\d+) OK \(\[(-?\d+), (-?\d+), (-?\d+), (-?\d+), (-?\d+), (-?\d+)\], \d+\)$")
CLAIM = "I24 (coset-type counts on a Ma quotient)"
PART = 13  # rows per module: one Mathlib load per part


# --- Mirror of MaCosetCounts.lean -------------------------------------------------------------

def max_marked(c, x):
    return c if (c - x) % 2 == 0 else c - 1


def class_vals(q, t0, c):
    """`classVals q t0 c`: x ∈ [−c, c] with x ≡ t0 (mod q)."""
    return [n - c for n in range(2 * c + 1) if (n - c - t0) % q == 0]


def val(w, c, y):
    return w[3] * y * y + w[4] * abs(y) - w[5] * max_marked(c, y)


def head(w, s):
    return w[0] + w[1] * s + w[2] * s * s


def tuples_ok(w, c, dmax, vs, m, j, s, t, v):
    """Lean's `tuplesOk`: j values so far with sum s, square sum t, value part v; a branch passes once their defect
    j t − s² exceeds dmax (it only grows), a leaf when its weighted row is ≥ 0."""
    if dmax < j * t - s * s:
        return True
    if m == 0:
        return 0 <= head(w, s) + v
    return all(tuples_ok(w, c, dmax, vs, m - 1, j + 1, s + y, t + y * y, v + val(w, c, y)) for y in vs)


def types_ok(w, p, q, c, dmax):
    """Lean's `typesOk`."""
    return all(tuples_ok(w, c, dmax, class_vals(q, y0, c), p - 1, 1, y0, y0 * y0, val(w, c, y0))
               for y0 in class_vals(1, 0, c))


def types_ok_plain(w, p, q, c, dmax):
    """`types_ok` without the pruning (every tuple enumerated, the defect tested at the leaf): the same Boolean."""
    def go(vs, m, s, t, v):
        if m == 0:
            return dmax < p * t - s * s or 0 <= head(w, s) + v
        return all(go(vs, m - 1, s + y, t + y * y, v + val(w, c, y)) for y in vs)
    return all(go(class_vals(q, y0, c), p - 1, y0, y0 * y0, val(w, c, y0)) for y0 in class_vals(1, 0, c))


def dmax_of(ms, k, lam, x):
    """p Q0 − Q1 = p (k + λ(c − 1)) − (k + λ(pc − 1))."""
    p = x["p"]
    c = math.prod(ms) // (x["r"] * p * math.prod(x["ks"]))
    return p * (k + lam * (c - 1)) - (k + lam * (p * c - 1))


def kills(ms, k, lam, x, pairs, check=types_ok):
    """Mirror of `MaCosetCert.Kills` (the cheap total before the type check; `check=types_ok_plain` to compare)."""
    p, r, ks, w = x["p"], x["r"], x["ks"], x["w"]
    v, h = math.prod(ms), r * p * math.prod(ks)
    if v % h:
        return False
    c = v // h
    return (is_prime_td(p) and r > 0 and x["i"] > 0 and ks != [] and all((p ** x["i"] + 1) % d == 0 for d in ks)
            and map_ok(ms, [r * p] + ks, x["A"]) and surj_cert(ms, [r * p] + ks, x["A"], x["P"])
            and (k - lam) % p ** x["e"] == 0 and 2 * x["b"] <= x["e"] and (p, r) in pairs
            and x["s"] * x["s"] == k + lam * (v - 1) and w[4] >= 0 and w[5] >= 0
            and total(ms, k, lam, x) < 0 and check(w, p, p ** x["b"], c, dmax_of(ms, k, lam, x)))


def total(ms, k, lam, x):
    """The weighted right sides: w0 r|K| + w1 s + w2 (k + λ(pc − 1)) + w3 (k + λ(c − 1)) + (wA − wM) k."""
    p, r, w = x["p"], x["r"], x["w"]
    c = math.prod(ms) // (r * p * math.prod(x["ks"]))
    return (w[0] * r * math.prod(x["ks"]) + w[1] * x["s"] + w[2] * (k + lam * (p * c - 1))
            + w[3] * (k + lam * (c - 1)) + (w[4] - w[5]) * k)


# --- Certificates -----------------------------------------------------------------------------

def cert(ms, k, lam, p, j, d, si, w):
    """`MaCosetCert` from the quotient ZMod (p^j) × ∏_{d_t > 1} ZMod d_t (ZMod (p^j) from factor si)."""
    v, n, pj = math.prod(ms), k - lam, p ** j
    src = [t for t, x in enumerate(d) if x > 1]
    ks = [d[t] for t in src] or [1]
    srcs = src or [si]
    A = [[0] * si + [1]] + [[0] * t + [1] for t in srcs]
    P = [[0] * si + [crt(1, pj, 0, d[si])]]
    for t, x in zip(srcs, ks):
        P.append([0] * t + [crt(1, x, 0, pj) if t == si else 1 % x])
    e = vp(n, p)
    return dict(p=p, r=p ** (j - 1), i=conj_exp(p, math.lcm(*ks)), e=e, b=e // 2, ks=ks, A=A, P=P,
                s=math.isqrt(k + lam * (v - 1)), w=list(w), c=v // (pj * math.prod(ks)))


def selfconj(p, m):
    return conj_exp(p, m) is not None


def divisors(n):
    return [x for x in range(1, n + 1) if n % x == 0]


def ma_quotients(ms, p):
    """The explorer's maximal Ma quotients (`count_types.py`): (si, j, d)."""
    odd = [m // p ** vp(m, p) for m in ms]
    valid = [d for d in itertools.product(*[divisors(o) for o in odd]) if selfconj(p, math.lcm(*d))]
    maximal = [d for d in valid if not any(e != d and all(x % y == 0 for x, y in zip(e, d)) for e in valid)]
    return [(si, vp(m, p), list(d)) for si, m in enumerate(ms) if vp(m, p) for d in maximal]


def parse_key(key):
    v, k, lam, ms = KEY.fullmatch(key).groups()
    return int(v), int(k), int(lam), [int(t) for t in ms.split(",")]


def check_exists(rows, weights, pairs):
    """No `exists` row is killed by any of the weights on any maximal Ma quotient (±s). Returns the tries,
    those the type check had to refuse (total < 0), and those where `types_ok_plain` (when small) agreed with
    `types_ok`."""
    tried, refused, compared = 0, 0, 0
    for r in rows:
        if r["status"] != "exists":
            continue
        v, k, lam, ms = parse_key(r["key"])
        n = k - lam
        if n <= 0 or math.isqrt(k + lam * (v - 1)) ** 2 != k + lam * (v - 1):
            continue
        for p in sorted({q for q in range(2, n + 1) if n % q == 0 and is_prime_td(q)}):
            if v % p or vp(n, p) < 2:
                continue
            for si, j, d in ma_quotients(ms, p):
                if (p, p ** (j - 1)) not in pairs:
                    continue
                for w in weights:
                    for sg in (1, -1):
                        x = cert(ms, k, lam, p, j, d, si, w)
                        x["s"] *= sg
                        tried += 1
                        assert not kills(ms, k, lam, x, pairs, types_ok), (r["id"], p, j, d, w, sg)
                        q, c, dm = p ** x["b"], x["c"], dmax_of(ms, k, lam, x)
                        if total(ms, k, lam, x) < 0:
                            refused += 1
                        if sum(len(class_vals(q, y0, c)) ** (p - 1) for y0 in range(-c, c + 1)) <= 20000:
                            assert types_ok(list(w), p, q, c, dm) == types_ok_plain(list(w), p, q, c, dm), (r["id"], w)
                            compared += 1
    return tried, refused, compared


# --- Lean -------------------------------------------------------------------------------------

def row_block(rid, ms, k, lam, x):
    """One row's namespace `MaCosetCountRows.N<id>` with its `not_hasSDS`."""
    v = math.prod(ms)
    group = " × ".join(f"ZMod {m}" for m in ms)
    lam_l = f"({lam})" if lam < 0 else str(lam)
    p, w = x["p"], x["w"]
    nl = "\n"
    certt = (f"⟨{p}, {x['r']}, {x['i']}, {x['e']}, {x['b']}, {lst(x['ks'])},{nl}"
             f"      {lst([lst(a) for a in x['A']])},{nl}"
             f"      {lst([lst(a) for a in x['P']])},{nl}"
             f"      {x['s']}, ⟨{', '.join(map(str, w))}⟩⟩")
    doc = (f"Open in Gordon's table (`SDS({v},{k},{lam},{lst(ms).replace(' ', '')})`, 2026-11-05).{nl}"
           f"I24 on the Ma quotient `ZMod {x['r'] * p} × Grp {lst(x['ks'])}` (`p = {p}`, `b = {x['b']}`, fibres "
           f"`c = {x['c']}`):{nl}each `u`-coset holds {p} values of `[−{x['c']}, {x['c']}]` congruent mod "
           f"{p ** x['b']}; the weights{nl}`({', '.join(map(str, w))})` "
           f"on `(1, Σy, (Σy)², Σy², Σ|y|, −Σ maxMarked)`{nl}"
           f"are `≥ 0` on every coset of defect `p Σy² − (Σy)² ≤ {dmax_of(ms, k, lam, x)}` and add up to "
           f"`{total(ms, k, lam, x)} < 0`.")
    ns = f"{PREFIX}.N{rid}"
    return f"""namespace {ns}

/-! ### N{rid}: no ({v}, {k}, {lam}) SDS in {group}

{doc}
-/

set_option maxRecDepth 100000 in
/-- N{rid}: no SDS ({v}, {k}, {lam}) in `{group}`. -/
theorem not_hasSDS : ¬ HasSDS ({group}) {k} {lam_l} :=
  MaCosetCert.not_hasSDS (w := ⟨{rid}, {lst(ms)}, {k}, {lam_l}⟩)
    (c := {certt}) (by decide +kernel) _

end {ns}
"""


def write_part(i, chunk):
    """`MaCosetCountRows/Part<i>.lean`: the rows of `chunk`, each in its own namespace."""
    ids = textwrap.fill(f"No SDS for {', '.join(rid for rid, *_ in chunk)}: I24 on a Ma quotient, one certificate "
                        "(`MaCosetCert`) per row, checked by `decide +kernel`. Generated by "
                        "`solver/macosetcountrows.py`.", 100)
    blocks = "\n".join(row_block(rid[1:], ms, k, lam, x) for rid, ms, k, lam, x in chunk)
    (ROOT / "lean" / PREFIX.replace(".", "/") / f"Part{i:02d}.lean").write_text(f"""module

public import SignedDifferenceSets.MaCosetCounts

/-!
# Coset-type count kills, part {i}

{ids}
-/

@[expose] public section

{blocks}""", encoding="utf-8", newline="\n")


def main(wanted):
    pairs = ma_pairs()
    inst = list(csv.DictReader(open(ROOT / "instances.csv", encoding="utf-8")))
    status = {r["id"]: r for r in inst}
    quot = {}
    for f in sorted(P16.glob("ct_*.out")):
        for line in f.read_text(encoding="utf-8").splitlines():
            m = KILL.match(line)
            if m and m.group(6) == "0" and m.group(7) == "lp":
                quot.setdefault(m.group(1), (int(m.group(2)), int(m.group(3)),
                                             [int(t) for t in m.group(4).split(",")], int(m.group(5))))
    weights = {}
    for line in (P16 / "cert_all.out").read_text(encoding="utf-8").splitlines():
        m = CERT.match(line.strip())
        if m:
            weights[m.group(1)] = [int(t) for t in m.groups()[1:]]
    for line in (P16 / "lean" / "cert_cut.out").read_text(encoding="utf-8").splitlines():
        m = CUT.match(line.strip())
        if m:
            quot[m.group(1)] = (int(m.group(2)), int(m.group(3)), [int(t) for t in m.group(4).split(",")],
                                int(m.group(5)))
            weights[m.group(1)] = [int(t) for t in m.group(6).split(",")]
    rows = []
    for r in csv.DictReader(open(P16 / "kills_final.tsv", encoding="utf-8"), delimiter="\t"):
        rid = r["id"]
        if r["pending"] or rid not in weights or (wanted and rid not in wanted):
            continue
        assert status[rid]["status"] == "open", rid
        v, k, lam, ms = parse_key(r["key"])
        p, j, d, si = quot[rid]
        x = cert(ms, k, lam, p, j, d, si, weights[rid])
        assert kills(ms, k, lam, x, pairs), (rid, x)
        assert kills(ms, k, lam, x, pairs, types_ok_plain), (rid, x)
        rows.append((rid, ms, k, lam, x))
    rows.sort(key=lambda t: int(t[0][1:]))
    tried, refused, compared = check_exists(inst, sorted({tuple(x["w"]) for *_, x in rows}), pairs)
    print(f"exists rows: {tried} (row, quotient, weights, sign) tries, none killed; {refused} by the type check alone; "
          f"pruned = plain type check on {compared}")
    out = ROOT / "lean" / PREFIX.replace(".", "/")
    out.mkdir(parents=True, exist_ok=True)
    if not wanted:
        for f in out.glob("*.lean"):
            f.unlink()
        for i in range(0, len(rows), PART):
            write_part(i // PART, rows[i:i + PART])
    if not wanted:
        TSV.write_text("".join(f"{rid}\tnone\t{CLAIM}; MaCosetCountRows\t{PREFIX}.{rid}.not_hasSDS\n"
                               for rid, *_ in rows), encoding="utf-8", newline="\n")
    print(len(rows), "rows:", " ".join(r[0] for r in rows))


if __name__ == "__main__":
    main(set(sys.argv[1:]))
