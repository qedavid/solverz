"""Writes the data of the figures in figures/: build/fig-open.dat (the cases open in version 2.0 by v, by what this paper
does with them), build/fig-sieve.dat (the census by family) and build/figures.tex (macros), from instances.csv, the Lean
sources and objects/ at numbers.py's baseline tag with numbers.py's definitions, and from build/sieve.tex and
build/census.tex. latexmk runs it after numbers.py, sieve.py and census.py; it checks its totals against their macros and
every set it draws against its definition, so the figures agree with the text."""
import csv
import importlib.util
import io
import re
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).parent
_spec = importlib.util.spec_from_file_location("p2_numbers", HERE / "numbers.py")  # not `numbers`: that is a stdlib module
nb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(nb)
_spec = importlib.util.spec_from_file_location("p2_sieve", HERE / "sieve.py")  # its families, their order and titles
sv = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(sv)

BANDS = [(0, 100), (100, 200), (200, 300), (300, 400), (400, 500)]  # as numbers.py's openBand A-E (Section 7's table)
BAND_MACROS = ["openBandA", "openBandB", "openBandC", "openBandD", "openBandE"]
UNION_BAND_MACROS = ["unionOpenBandA", "unionOpenBandB", "unionOpenBandC", "unionOpenBandD", "unionOpenBandE"]  # census.py
OPEN_YMAX_STEP = 1000  # Figure 1's y-axis ends at the next multiple of this above the highest bar plus its label
OPEN_YMAX_ROOM = 500
BAND_LABELS = ["$<100$", "$100$--$199$", "$200$--$299$", "$300$--$399$", "$400$--$499$"]
KEY = re.compile(r"SDS\((\d+),")


class Fate:
    """What this paper does with a case open in version 2.0 (numbers.split's parts)."""
    OURS = "ours"          # settled here (ourRows)
    VERIFIED = "verified"  # verified here: published results or Johnson's sets (sieveElsewhere)
    OPEN = "open"          # not settled here (stillOpen)


COLUMNS = [Fate.OPEN, Fate.OURS, Fate.VERIFIED]  # stacking order, bottom to top

# Figure of the contraction (Section 2): a real signed difference set on Z_6, contracted to Z_3 by x -> x mod 3.
CONTR_V, CONTR_H = 6, 3
CONTR_D = [1, 1, 0, 1, -1, 0]  # [0]+[1]+[3]-[4]: parameters (6,4,0), a CW(6,4)
CONTR_K, CONTR_LAM = 4, 0


# Figure of the non-cyclic Ma example (Section 4): the (9,8,-1) set `sds981` on Z_3^2 and its Ma-Schmidt form, from Lean.
MA_STATEMENT = "lean/SignedDifferenceSets/Tests/Statement.lean"
MA_TESTS = "lean/SignedDifferenceSets/Tests/MaNonCyclic.lean"
MA_K, MA_LAM, MA_P = 8, -1, 3
MA_COSETS_OF = (1, 1)  # the subgroup whose cosets panel (a) marks
MA_SUBGROUPS = [(0, 1), (1, 0), (1, 1), (1, 2)]  # the four subgroups of order 3, by a generator
MA_SET = re.compile(r"def sds981 .*?:= fun p =>\s*!\[(.*?)\] p\.1 p\.2", re.S)
MA_ROW = re.compile(r"!\[([^\]]*)\]")
MA_SUM = re.compile(r"theorem sds981_eq_subgroup_sum.*?:=\s*by", re.S)
MA_TERM = re.compile(r"([+-]?)\s*shiftedSubgroup \((\d), (\d)\) \((\d), (\d)\) y")

# Figure of halving (Section 4): the (54,38,2) set O79 of N448 on Z_3 x Z_3 x Z_6 = Z_2 x K, K = Z_3^3, and its halves Z, T in
# Lean (Doubling/N448.lean: bit masks over K's element numbers, first factor most significant).
HALF_OBJECT = "objects/O79.txt"
HALF_OBJECT_GROUP = "C3xC3xC6 "
HALF_LEAN = "lean/SignedDifferenceSets/Doubling/N448.lean"
HALF_K, HALF_LAM = 38, 2
HALF_W = 27  # |K|
HALF_MASK = re.compile(r"def (zPlus|zMinus|tPlus|tMinus) : ℕ := (0x[0-9a-f]+)")


@dataclass(frozen=True)
class SieveRow:
    """One bar of the census figure: the stacked segments, left to right."""
    label: str
    left: int = 0  # still open after this step, more to settle
    open: int = 0  # open after this paper (the last bar)
    settled: int = 0  # settled by this family
    elsewhere: int = 0  # decided elsewhere

    def end(self) -> int:
        return self.left + self.open + self.settled + self.elsewhere

    def step(self) -> int:
        return self.settled + self.elsewhere


class Part:
    """Which half a nonzero value of D comes from (figure of halving)."""
    Z = 0
    T = 1


def fates(split) -> dict[str, str]:
    """numbers.split's parts of the cases open in version 2.0: case id -> Fate."""
    out = {r["id"]: Fate.OURS for r in split.ours} | {r["id"]: Fate.OPEN for r in split.still_open}
    out |= {r["id"]: Fate.VERIFIED for r in split.published} | {i: Fate.VERIFIED for i in split.johnson}
    assert len(out) == len(split.reference), "numbers.split's parts overlap"
    return out


def paper_number(numbers_tex: str, name: str) -> int:
    m = re.search(r"\\newcommand\{\\" + name + r"\}\{((?:[^{}]|\{,\})*)\}$", numbers_tex, re.M)
    assert m, f"{name} missing from build/numbers.tex (run numbers.py first)"
    return int(m.group(1).replace("{,}", ""))


def contraction() -> list[int]:
    """Checks CONTR_D is a signed difference set with its parameters and Lemma contraction for its coset sums; returns them."""
    D, v, c = CONTR_D, CONTR_V, CONTR_V // CONTR_H
    assert sum(d != 0 for d in D) == CONTR_K
    assert all(sum(D[x] * D[(x + g) % v] for x in range(v)) == CONTR_LAM for g in range(1, v))
    a = [sum(D[x] for x in range(v) if x % CONTR_H == h) for h in range(CONTR_H)]
    s = sum(D)
    assert s * s == CONTR_K + CONTR_LAM * (v - 1) and sum(a) == s
    assert sum(x * x for x in a) == CONTR_K + CONTR_LAM * (c - 1)
    assert all(sum(a[h] * a[(h + g) % CONTR_H] for h in range(CONTR_H)) == CONTR_LAM * c for g in range(1, CONTR_H))
    assert all(abs(x) <= c for x in a) and sum(map(abs, a)) <= CONTR_K and (CONTR_K - sum(map(abs, a))) % 2 == 0
    return a


def is_sds(D: dict, add, k: int, lam: int) -> bool:
    """D: element -> {0, +-1} on a finite abelian group with addition `add`; its first key is the zero."""
    els = list(D)
    return (all(D[x] in (-1, 0, 1) for x in els) and sum(D[x] != 0 for x in els) == k
            and all(sum(D[x] * D[add(x, g)] for x in els) == lam for g in els[1:]))


def ma_noncyclic() -> list[str]:
    """sds981 from Lean: checks it is a (9,8,-1) set, that every coset of every subgroup of order 3 carries two values not
    congruent mod 3, and its Ma-Schmidt form; returns the macros of figures/ma-noncyclic.tex."""
    body = MA_SET.search(nb.baseline_text(MA_STATEMENT)).group(1)
    rows = [[int(x) for x in r.split(",")] for r in MA_ROW.findall(body)]
    p = MA_P
    D = {(r, c): rows[r][c] for r in range(p) for c in range(p)}  # Lean: row = first coordinate
    add = lambda x, y: ((x[0] + y[0]) % p, (x[1] + y[1]) % p)  # noqa: E731
    assert is_sds(D, add, MA_K, MA_LAM) and (MA_K - MA_LAM) % p ** 2 == 0
    coset = lambda u, x: [add(x, (m * u[0] % p, m * u[1] % p)) for m in range(p)]  # noqa: E731
    assert all(len({D[y] % p for y in coset(u, x)}) > 1 for u in MA_SUBGROUPS for x in D)  # sds981_not_modEq_on_coset
    body = MA_SUM.search(nb.baseline_text(MA_TESTS)).group(0)
    terms = [(-1 if s == "-" else 1, (int(a), int(b)), (int(c), int(d))) for s, a, b, c, d in MA_TERM.findall(body)]
    assert sorted(u for _, u, _ in terms) == sorted(MA_SUBGROUPS)
    assert all(D[y] == sum(s for s, u, x in terms if y in coset(u, x)) for y in D)  # sds981_eq_subgroup_sum
    index = {y: i for i in range(p) for y in coset(MA_COSETS_OF, (0, i))}  # each coset meets row 0 once
    assert len(index) == p * p
    return [nb.macro("figMaD", ",".join(f"{r}/{c}/{D[r, c]}/{index[r, c]}" for r, c in D)),
            nb.macro("figMaTerms", ",".join(f"{t}/{'+' if s > 0 else '-'}/{u[0]}/{u[1]}/{x[0]}/{x[1]}"
                                            for t, (s, u, x) in enumerate(terms))),
            nb.macro("figMaCells", ",".join(f"{t}/{y[0]}/{y[1]}" for t, (_, u, x) in enumerate(terms)
                                            for y in coset(u, x)))]


def halving() -> list[str]:
    """O79 on Z_3 x Z_3 x Z_6 read as D on Z_2 x K by c -> (c mod 2, c mod 3) (Lean's N448.iso): checks it is a (54,38,2)
    set and that D(0,y) = Z(y)+T(y), D(1,y) = Z(y)-T(y) for Lean's halves Z, a (27,10,1) set, and T, a (27,9,0) set, with
    disjoint supports (Theorem halving); returns the macros of figures/halving.tex. Element i of K is (i//9, i//3 % 3, i % 3)."""
    lines = nb.baseline_text(HALF_OBJECT).splitlines()
    assert lines[0].startswith(HALF_OBJECT_GROUP)
    obj = {}
    for line in lines[1:]:
        if line.strip():
            a, b, c, sign = line.split()
            obj[int(a), int(b), int(c)] = 1 if sign == "+" else -1
    G = {(a, b, c): obj.get((a, b, c), 0) for a in range(3) for b in range(3) for c in range(6)}
    assert is_sds(G, lambda x, y: ((x[0] + y[0]) % 3, (x[1] + y[1]) % 3, (x[2] + y[2]) % 6), HALF_K, HALF_LAM)
    K = [(i // 9, i // 3 % 3, i % 3) for i in range(HALF_W)]
    crt = {(c % 2, c % 3): c for c in range(6)}
    D = {(e, i): G[y[0], y[1], crt[e, y[2]]] for e in range(2) for i, y in enumerate(K)}
    masks = {name: int(value, 16) for name, value in HALF_MASK.findall(nb.baseline_text(HALF_LEAN))}
    bits = lambda plus, minus: [(plus >> i & 1) - (minus >> i & 1) for i in range(HALF_W)]  # noqa: E731
    Z, T = bits(masks["zPlus"], masks["zMinus"]), bits(masks["tPlus"], masks["tMinus"])
    add_k = lambda i, j: K.index(tuple((a + b) % 3 for a, b in zip(K[i], K[j])))  # noqa: E731
    k1, lam1, k2 = (HALF_K + HALF_LAM) // 4, HALF_LAM // 2, (HALF_K - HALF_LAM) // 4
    assert is_sds(dict(enumerate(Z)), add_k, k1, lam1) and is_sds(dict(enumerate(T)), add_k, k2, 0)
    assert all(Z[i] == 0 or T[i] == 0 for i in range(HALF_W))
    assert all(D[0, i] == Z[i] + T[i] and D[1, i] == Z[i] - T[i] for i in range(HALF_W))
    return [nb.macro("figHalfD", ",".join(f"{e}/{i}/{D[e, i]}/{Part.Z if Z[i] else Part.T}"
                                          for (e, i) in D if D[e, i])),
            nb.macro("figHalfZ", ",".join(f"{i}/{x}" for i, x in enumerate(Z) if x)),
            nb.macro("figHalfT", ",".join(f"{i}/{x}" for i, x in enumerate(T) if x)),
            nb.macro("figHalfParams", f"$({2 * HALF_W},{HALF_K},{HALF_LAM})$"),
            nb.macro("figHalfN", str(HALF_K - HALF_LAM)),
            nb.macro("figHalfZParams", f"$({HALF_W},{k1},{lam1})$"),
            nb.macro("figHalfTParams", f"$({HALF_W},{k2},0)$")]


def sieve_figure(paper: str) -> tuple[str, list[str]]:
    """The census by family from build/sieve.tex (sieve.py), its flow checked against build/numbers.tex; returns
    build/fig-sieve.dat and the macros of figures/sieve.tex. Rows top to bottom: the start, the families in sieve order,
    the cases decided elsewhere, what stays open."""
    sieve = (nb.BUILD / "sieve.tex").read_text(encoding="utf-8")
    start, still_open = paper_number(paper, "openAfterHeWu"), paper_number(paper, "stillOpen")
    rows = [SieveRow("Open in version 2.0", left=start)]
    left = start
    for f in sv.Family:
        settled = paper_number(sieve, f"sieve{sv.FAMILY_MACRO[f]}")
        left -= settled
        assert left == paper_number(sieve, f"sieveLeft{sv.FAMILY_MACRO[f]}"), f
        rows.append(SieveRow(sv.FAMILY_TITLE[f], left=left, settled=settled))  # titles only: the sections may renumber
    elsewhere = paper_number(sieve, "sieveElsewhere")
    assert left - elsewhere == still_open
    rows += [SieveRow("Verified here", left=still_open, elsewhere=elsewhere),
             SieveRow("Not settled here", open=still_open)]
    dat = ["row\tlabel\tleft\topen\tsettled\telsewhere"]
    dat += [f"{i}\t{{{r.label}}}\t{r.left}\t{r.open}\t{r.settled}\t{r.elsewhere}" for i, r in enumerate(rows)]
    labels = ",".join(f"{i}/{r.left + r.open}/{{{nb.fmt(r.left + r.open)}}}/{'w' if r.open else 'b'}/{r.end()}/"
                      f"{{{'-' + nb.fmt(r.step()) if r.step() else '0' if 1 <= i <= len(sv.Family) else ''}}}"
                      for i, r in enumerate(rows))  # row/open part's end/its count/its text style (white, black)/bar end/the step's count
    return "\n".join(dat) + "\n", [nb.macro("figSieveLabels", labels)]


def main() -> None:
    rows = list(csv.DictReader(io.StringIO(nb.baseline_text("instances.csv"))))
    split = nb.split(rows)
    fate = fates(split)
    by_band = [Counter() for _ in BANDS]
    reference_by_band = Counter()  # the cases open in version 2.0 per band, counted apart from their fates
    for r in split.reference:
        v = int(KEY.match(r["key"]).group(1))
        (i,) = [i for i, (lo, hi) in enumerate(BANDS) if lo <= v < hi]
        by_band[i][fate[r["id"]]] += 1
        reference_by_band[i] += 1
    total = sum(by_band, Counter())

    paper = (nb.BUILD / "numbers.tex").read_text(encoding="utf-8")
    sieve = (nb.BUILD / "sieve.tex").read_text(encoding="utf-8")
    census = (nb.BUILD / "census.tex").read_text(encoding="utf-8")
    assert sum(total.values()) == paper_number(paper, "openAfterHeWu") == paper_number(census, "gordonVtwoOpen")
    assert total[Fate.OURS] == paper_number(paper, "ourRows")
    assert total[Fate.VERIFIED] == paper_number(sieve, "sieveElsewhere") == (
        paper_number(paper, "correctionsOpen") + paper_number(paper, "johnsonCertified"))
    assert total[Fate.OPEN] == paper_number(paper, "stillOpen")
    union = [paper_number(census, name) for name in UNION_BAND_MACROS]
    assert sum(union) == paper_number(census, "unionOpen")
    for i, (band, name) in enumerate(zip(by_band, BAND_MACROS)):
        assert sum(band[col] for col in COLUMNS) == reference_by_band[i], f"band {i}: segments miss open cases of v2.0"
        assert band[Fate.OPEN] == paper_number(paper, name), name
        assert union[i] <= band[Fate.OPEN], f"band {i}: more open everywhere than not settled here"

    lines = ["band\tlabel\t" + "\t".join(COLUMNS) + "\ttotal"]
    lines += [f"{i}\t{{{label}}}\t" + "\t".join(str(b[col]) for col in COLUMNS) + f"\t{sum(b.values())}"
              for i, (label, b) in enumerate(zip(BAND_LABELS, by_band))]
    top = max(sum(b.values()) for b in by_band) + OPEN_YMAX_ROOM
    a = contraction()
    macros = [nb.macro("figOpenYmax", str(-(-top // OPEN_YMAX_STEP) * OPEN_YMAX_STEP)),
              nb.macro("figOpenLabels", ",".join(f"{i}/{sum(b.values())}/{{{nb.fmt(u)}}}"
                                                 for i, (b, u) in enumerate(zip(by_band, union)))),  # band/bar height/open everywhere
              nb.macro("figContrD", ",".join(f"{x}/{d}" for x, d in enumerate(CONTR_D))),
              nb.macro("figContrA", ",".join(f"{h}/{x}" for h, x in enumerate(a)))]
    sieve_dat, sieve_macros = sieve_figure(paper)
    macros += ma_noncyclic() + halving() + sieve_macros
    nb.BUILD.mkdir(exist_ok=True)
    (nb.BUILD / "fig-open.dat").write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    (nb.BUILD / "fig-sieve.dat").write_text(sieve_dat, encoding="utf-8", newline="\n")
    (nb.BUILD / "figures.tex").write_text("".join(macros), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
