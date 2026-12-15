"""The numbers of Section 9.2 (the open cases): their types, our searches on them, the worked case. Writes
build/numbers_open.tex (as drafts/numbers_open.py did, which this replaces). latexmk runs it after census.py.

The open cases are the sieve's (data/census/open.tsv), so a case that leaves the open count (Johnson's certified sets)
leaves every number here. Per case it reads data/open/typology.tsv and searches.tsv (the A9 scripts beside them, rerun on
the sieve's open set; they must cover every open case), data/open/worked-N280.tsv, and data/cases.tsv (census.py: the
claims of other sources, for the column 'open in every source' and the check against Johnson).
"""
import sys
from pathlib import Path

HERE = Path(__file__).parent
sys.path[:] = [p for p in sys.path if Path(p or ".").resolve() != HERE.resolve()]  # numbers.py here shadows the stdlib's
import csv  # noqa: E402
import importlib.util  # noqa: E402
import math  # noqa: E402
import re  # noqa: E402
import statistics  # noqa: E402
import subprocess  # noqa: E402
from collections import Counter  # noqa: E402

DATA = HERE / "data" / "open"
sys.path[:0] = [str(DATA)]
_spec = importlib.util.spec_from_file_location("p2_numbers", HERE / "numbers.py")  # not `numbers`: a stdlib module
nb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(nb)
import common  # noqa: E402  (data/open/common.py: factorint, cyclic_subgroup, self_conjugate, divisors)
import worked  # noqa: E402  (data/open/worked.py: contractions, c4_ok)

OPEN_TSV = HERE / "data" / "census" / "open.tsv"
CASES_TSV = HERE / "data" / "cases.tsv"
TYPOLOGY = DATA / "typology.tsv"
SEARCHES = DATA / "searches.tsv"
WORKED = DATA / "worked-N280.tsv"
WORKED_CASE = "N280"
EXHAUSTIVE = "exhaustive"
OUTPUT_NONE = "none"
CERT_SMALL_HOURS, CERT_LARGE_HOURS = 1, 60  # kernel-time bands of the A9 search report
STAGE_RULE, STAGE_LEAN = "verified-rule-fires", "lean-row-outside-root"
JOHNSON = "johnson"  # data/cases.tsv's source id
DECIDED = (nb.NONE, nb.EXISTS)
# A9's structural types -> keys of \opentype{<key>}{<field>} (descriptive, no internal IDs)
TYPE_KEY = {
    "L1-trivial-multiplier": "TrivialMult",
    "L2-no-self-conjugate-prime": "NoSelfConj",
    "L3-self-conjugate-even": "SelfConjEven",
    "G1-two-primes-in-gcd": "TwoPrimes",
    "G2-p-simple": "PSimple",
    "G3-p2-cyclic-sylow": "PSquareCyclic",
    "G4-p2-sylow-rank2": "PSquareRank",
    "G5-p2b-b>=2": "PHighEven",
    "G6-p-odd-power>=3": "PHighOdd",
}
SEARCH_CLASSES = (("exh", "Exh"), ("noproof", "NoProof"), ("cut", "Cut"), ("never", "Never"))
WORKED_QUOTIENTS = {"Three": [3], "Five": [5], "Nine": [3, 3]}  # quotients of Z3 x Z15 enumerated in the worked case


def read_tsv(path: Path) -> list[dict]:
    with path.open(encoding="utf-8", errors="replace") as f:
        return list(csv.DictReader(f, delimiter="\t"))


LEAN_DIR = HERE.parents[1] / "lean"
# the library's files in the repository (git-tracked); generated files that were never committed do not count
TRACKED_LEAN = set(subprocess.run(["git", "ls-files", "--", "."], cwd=LEAN_DIR, capture_output=True, text=True,
                                  check=True).stdout.splitlines())
LEAN_DETAIL = re.compile(r"\blean ([^;]+)")


def lean_files(detail: str) -> list[str]:
    """The files of the Lean modules named in a typology detail ("lean A.B,C.D; ..."), relative to lean/."""
    m = LEAN_DETAIL.search(detail)
    mods = [s.strip() for s in m.group(1).split(",")] if m else []
    return [f"SignedDifferenceSets/{mod.replace('.', '/')}.lean" for mod in mods if mod]


def invariants(group: str) -> list[int]:
    return [int(x) for x in group.replace("Z", "").split("x")]


def group_tex(ms: list[int]) -> str:
    return r"\mathbb{Z}_{" + r"}\times\mathbb{Z}_{".join(map(str, ms)) + "}"


def case_tex(r: dict) -> str:
    return f"$({r['v']},{r['k']},{r['lam']})$ in ${group_tex(invariants(r['group']))}$"


def by_size(rows: list[dict]) -> list[dict]:
    return sorted(rows, key=lambda r: (int(r["v"]), int(r["id"][1:])))


def sci(x: float) -> str:
    """6.0\\cdot 10^{8} (for math mode)."""
    e = math.floor(math.log10(x))
    return f"{x / 10 ** e:.1f}\\cdot 10^{{{e}}}"


def search_class(recs: list[dict]) -> str:
    if any(x["kind"] == EXHAUSTIVE for x in recs):
        return "exh"
    if any(x["output"].startswith(OUTPUT_NONE) for x in recs):
        return "noproof"
    return "cut"


def claims(cell: str) -> dict[str, str]:
    """data/cases.tsv's claims cell -> source -> verdict."""
    return {src: verdict for src, verdict, _ in (c.split(":") for c in cell.split(";") if c)}


REDUCTION_FORMAL = re.compile(r"Lean|published|Tan|\bC\d+")  # a reduction backed by Lean, a claim in Lean, or print
EVIDENCE_ONE_PROGRAM = "no Review"  # an exact recomputation validated but not repeated by a second program
EXH_REVIEW_ONLY, EXH_ONE_PROGRAM, UNION_EXH = 114, 138, 12  # R153 F5 and R152 F9 (scratch/audit/R153/e_label.py)
TWO_PRIMES_SETTLED = 1261  # R152 F6 (scratch/audit/R152/twoprimes.py)
CENSUS_OURS = "ours"  # data/cases.tsv's census column: settled here


def review_only(exhaustive: list[dict]) -> bool:
    """A case's exhaustive records rest on a reduction proved only in our reviewed notes (label E', F5 of the final
    review): none has a reduction backed by Lean, a claim in Lean or print. census.py labels Table tab:smallest by it."""
    return not any(REDUCTION_FORMAL.search(x["reduction"]) for x in exhaustive)


def exhaustive_caveats(rows: list[dict], recs: dict[str, list[dict]]) -> list[str]:
    """The cases labelled E whose every exhaustive record has a reduction supported by a review only (no Lean, no
    claim in Lean, no print), those whose every exhaustive record is an exact list of one program (Appendix B.3, R153
    F5), and the cases open in every source with label E (Section 10.4, R152 F9)."""
    exh = {r["id"]: [x for x in recs[r["id"]] if x["kind"] == EXHAUSTIVE] for r in rows if r["search"] == "exh"}
    review = {i for i, xs in exh.items() if review_only(xs)}
    one = {i for i, xs in exh.items() if all(EVIDENCE_ONE_PROGRAM in x["evidence"] for x in xs)}
    union = sum(r["union"] and r["search"] == "exh" for r in rows)
    assert not review & one, "a case labelled E in both caveats: B.3 counts them apart"
    assert (len(review), len(one), union) == (EXH_REVIEW_ONLY, EXH_ONE_PROGRAM, UNION_EXH), (len(review), len(one), union)
    coprime = {r["id"] for r in rows if r["gcd"] == "1"}
    return [nb.macro("openSearchExhReviewOnly", nb.fmt(len(review))),
            nb.macro("openSearchExhReviewOnlyCoprime", nb.fmt(len(review & coprime))),
            nb.macro("openSearchExhStrict", nb.fmt(len(exh) - len(review))),
            nb.macro("openSearchExhStrictCoprime", nb.fmt(len(set(exh) & coprime) - len(review & coprime))),
            nb.macro("openSearchExhOneProgram", nb.fmt(len(one))), nb.macro("unionOpenSearchExh", nb.fmt(union))]


def two_primes(rows: list[dict]) -> list[str]:
    """The cases settled here in which two primes divide gcd(v,n) (Section 10.5, R152 F6); the same test on the open
    cases must give their type G1."""
    def many(key: str) -> bool:
        v, k, lam = (int(x) for x in re.match(r"SDS\((\d+),(\d+),(-?\d+),", key).groups())
        return len(common.factorint(math.gcd(v, k - lam))) >= 2
    open_keys = {r["id"]: r["key"] for r in read_tsv(CASES_TSV) if r["id"] in {x["id"] for x in rows}}
    assert all(many(open_keys[r["id"]]) == (r["type"] == "G1-two-primes-in-gcd") for r in rows), "type G1 is not this test"
    settled = sum(many(r["key"]) for r in read_tsv(CASES_TSV) if r["census"] == CENSUS_OURS)
    assert settled == TWO_PRIMES_SETTLED, settled
    return [nb.macro("twoPrimesSettled", nb.fmt(settled))]


def open_macros() -> list[str]:
    open_ids = [r["id"] for r in read_tsv(OPEN_TSV)]
    typology = {r["id"]: r for r in read_tsv(TYPOLOGY)}
    missing = set(open_ids) - set(typology)
    if missing:
        raise SystemExit(f"data/open/typology.tsv misses {len(missing)} open cases: rerun typology.py and searches.py")
    rows = [typology[i] for i in open_ids]
    cases = {r["id"]: claims(r["claims"]) for r in read_tsv(CASES_TSV)}
    recs: dict[str, list[dict]] = {}
    for x in read_tsv(SEARCHES):
        recs.setdefault(x["id"], []).append(x)
    for r in rows:
        r["search"] = search_class(recs[r["id"]]) if r["id"] in recs else "never"
        r["union"] = not any(v in DECIDED for v in cases[r["id"]].values())  # open in every source
        r["johnson"] = cases[r["id"]].get(JOHNSON, "open")
    coprime = [r for r in rows if r["gcd"] == "1"]
    shared = [r for r in rows if r["gcd"] != "1"]
    m, k = nb.macro, nb.keyed
    out = [m("openCoprime", nb.fmt(len(coprime)))]

    # why they are open: per structural type
    for code, key in TYPE_KEY.items():
        S = [r for r in rows if r["type"] == code]
        sc = Counter(r["search"] for r in S)
        out += [k("opentype", key + "cases", nb.fmt(len(S))),
                k("opentype", key + "cyclic", nb.fmt(sum("x" not in r["group"] for r in S))),
                k("opentype", key + "smallest", case_tex(by_size(S)[0])),
                k("opentype", key + "union", nb.fmt(sum(r["union"] for r in S)))]
        out += [k("opentype", key + cls, nb.fmt(sc[cls])) for cls, _ in SEARCH_CLASSES]
        if S[0]["gcd"] == "1":
            out.append(k("opentype", key + "orbits", nb.fmt(round(statistics.median(int(r["M_orbits"]) for r in S)))))
    triv = [r for r in coprime if r["type"] == "L1-trivial-multiplier"]
    fixed = [r for r in triv if any((q - 1) % invariants(r["group"])[-1] == 0 for q in common.factorint(int(r["n"])))]
    out += [m("openTrivialMultFixed", nb.fmt(len(fixed))), m("openTrivialMultMeet", nb.fmt(len(triv) - len(fixed))),
            m("openGcdQuotientMult", nb.fmt(sum(int(r["MV_order"]) > 1 for r in shared)))]
    # consistency: Turyn's theorem kills a self-conjugate prime with odd exponent, so no open case has one
    for r in coprime:
        n, e = int(r["n"]), invariants(r["group"])[-1]
        ws = [w for w in common.divisors(e) if w > 2]
        if any(f % 2 and any(common.self_conjugate(q, w) for w in ws) for q, f in common.factorint(n).items()):
            raise SystemExit(f"{r['id']}: self-conjugate prime with odd exponent in an open case")

    # searches (the labels E and N)
    sc = Counter(r["search"] for r in rows)
    scc = Counter(r["search"] for r in coprime)
    if scc["never"]:
        raise SystemExit("open.tex says every case with gcd(v,n) = 1 was searched; it no longer holds")
    for cls, name in SEARCH_CLASSES:
        out += [m(f"openSearch{name}", nb.fmt(sc[cls])), m(f"openSearch{name}Coprime", nb.fmt(scc[cls]))]
        jo = Counter(r["johnson"] for r in rows if r["search"] == cls)
        out += [m(f"openSearch{name}JohnsonSet", nb.fmt(jo[nb.EXISTS])),
                m(f"openSearch{name}JohnsonNone", nb.fmt(jo[nb.NONE])),
                m(f"openSearch{name}JohnsonOpen", nb.fmt(jo["open"]))]
    if any(r["search"] == "exh" and r["johnson"] == nb.EXISTS for r in rows):
        raise SystemExit("Johnson gives a set for a case our exhaustive search excludes")
    out.append(m("openSearched", nb.fmt(len(rows) - sc["never"])))
    out += exhaustive_caveats(rows, recs) + two_primes(rows)
    hours = [r["est_hours"] for r in rows if r["search"] == "exh"]
    bands = Counter("none" if h == "" else "small" if float(h) <= CERT_SMALL_HOURS else
                    "mid" if float(h) <= CERT_LARGE_HOURS else "large" for h in hours)
    out += [m("openCertSmallHours", str(CERT_SMALL_HOURS)), m("openCertLargeHours", str(CERT_LARGE_HOURS)),
            m("openExhCertSmall", nb.fmt(bands["small"])), m("openExhCertMid", nb.fmt(bands["mid"])),
            m("openExhCertLarge", nb.fmt(bands["large"])), m("openExhCertUnmeasured", nb.fmt(bands["none"]))]
    stage = Counter(r["stage"] for r in rows)
    outside = [r for r in rows if r["stage"] == STAGE_LEAN]
    tracked = sum(any(f in TRACKED_LEAN for f in lean_files(r["detail"])) for r in outside)  # R147 O3
    out += [m("openRuleFires", nb.fmt(stage[STAGE_RULE])), m("openLeanOutside", nb.fmt(tracked)),
            m("openLeanOutsideUntracked", nb.fmt(len(outside) - tracked))]
    return out + worked_macros(rows)


def worked_macros(rows: list[dict]) -> list[str]:
    """The worked case, recomputed from its key and data/open/worked-N280.tsv."""
    m = nb.macro
    w = next(r for r in rows if r["id"] == WORKED_CASE)
    if by_size(rows)[0]["id"] != WORKED_CASE:
        raise SystemExit("open.tex calls the worked case the smallest open case; it no longer is")
    v, kk, lam, n = (int(w[f]) for f in ("v", "k", "lam", "n"))
    ms = invariants(w["group"])
    e = ms[-1]
    s = math.isqrt(n + lam * v)
    if s * s != n + lam * v or len(common.factorint(n)) != 1 or n % e != 1:
        raise SystemExit("open.tex assumes n prime with n = 1 mod exp G for the worked case")
    twin = next(r for r in by_size(rows) if r["id"] != WORKED_CASE and r["v"] == w["v"] and r["group"] == w["group"]
                and r["n"] == w["n"])
    out = [m("wkV", str(v)), m("wkK", str(kk)), m("wkLam", str(lam)), m("wkGroup", group_tex(ms)), m("wkN", str(n)),
           m("wkSsq", str(s * s)), m("wkS", str(s)), m("wkPlus", str((kk + s) // 2)), m("wkMinus", str((kk - s) // 2)),
           m("wkExp", str(e)), m("wkOrbits", w["M_orbits"]),
           m("wkSplit", str(sum(math.gcd(a, e) == 1 for a in range(1, e)) // len(common.cyclic_subgroup(n, e)))),
           m("wkTwinK", twin["k"]), m("wkTwinLam", twin["lam"])]
    ws = [str(d) for d in common.divisors(e) if d > 2]
    out.append(m("wkDivisors", f"${'$, $'.join(ws[:-1])}$ and ${ws[-1]}$" if len(ws) > 1 else f"${ws[0]}$"))
    for name, H in WORKED_QUOTIENTS.items():
        c = v // math.prod(H)
        W = [x for x in worked.contractions(H, c, n, lam, s) if worked.c4_ok(x, c, kk)]
        out += [m(f"wkFib{name}", str(c)), m(f"wkImg{name}", nb.fmt(len(W))), m(f"wkQuot{name}", group_tex(H))]
        if name == "Three":
            out.append(m("wkExThree", "(" + ",".join(map(str, W[0])) + ")"))
    rec = {(r["record"], r["field"]): r["value"] for r in read_tsv(WORKED)}
    cuts = [r for r in ("b1", "b1c", "b1d") if rec[(r, "status")] == "CUT"]
    longest = max(cuts, key=lambda r: float(rec[(r, "run_seconds")]))
    out += [m("wkCutRuns", str(len(cuts))), m("wkCutSeconds", f"{float(rec[(longest, 'run_seconds')]):.0f}"),
            m("wkCutNodes", sci(float(rec[(longest, "closed_nodes")]))),
            m("wkMetricNodes", sci(float(rec[("metric", "closed_nodes")]))),
            m("wkSpecSeconds", f"{float(rec[('spectral', 'wall_seconds')]):.1f}"),
            m("wkSpecRank", rec[("spectral", "rank")]), m("wkSpecLattices", rec[("spectral", "lattices")]),
            m("wkCertHours", f"{float(rec[('cost', 'est_hours')]):.1f}")]
    if rec[("metric", "outcome")] != OUTPUT_NONE or rec[("spectral", "status")] != OUTPUT_NONE:
        raise SystemExit("open.tex says both floating-point searches report none for the worked case")
    return out


def main() -> None:
    nb.BUILD.mkdir(exist_ok=True)
    (nb.BUILD / "numbers_open.tex").write_text("".join(open_macros()), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
