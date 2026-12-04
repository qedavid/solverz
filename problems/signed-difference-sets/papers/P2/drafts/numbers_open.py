"""Patch for numbers.py: the numbers of the Open cases section (drafts/open.tex). python numbers_open.py -> build/numbers_open.tex.

Reads the open-case data copied into data/open/ (typology.tsv, searches.tsv from the A9 scripts beside them; worked-N280.tsv from
extract_worked.py) and checks that its cases are exactly the open cases at the baseline tag. To merge: move open_macros() into
numbers.py and append its output to `out` in main(); the draft then needs no \\input of its own.
"""
import csv
import importlib.util
import io
import math
import statistics
import sys
from collections import Counter
from pathlib import Path

P2 = Path(__file__).resolve().parents[1]
DATA = P2 / "data" / "open"
sys.path[:0] = [str(DATA)]
# papers/P2/numbers.py (fmt, macro, keyed, baseline_text, BUILD), loaded by path: `numbers` is also a stdlib module
_spec = importlib.util.spec_from_file_location("p2_numbers", P2 / "numbers.py")
nb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(nb)
import common  # noqa: E402  (data/open/common.py: factorint, cyclic_subgroup, self_conjugate, divisors, orbit_count)
import worked  # noqa: E402  (data/open/worked.py: contractions, c4_ok)

TYPOLOGY = DATA / "typology.tsv"
SEARCHES = DATA / "searches.tsv"
WORKED = DATA / "worked-N280.tsv"
WORKED_CASE = "N280"
STATUS_OPEN = "open"
EXHAUSTIVE, NO_PROOF = "exhaustive", "no-proof"
OUTPUT_NONE = "none"
CERT_SMALL_HOURS, CERT_LARGE_HOURS = 1, 60  # kernel-time bands of the A9 search report
STAGE_RULE, STAGE_LEAN = "verified-rule-fires", "lean-row-outside-root"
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
WORKED_QUOTIENTS = {"Three": [3], "Five": [5], "Nine": [3, 3]}  # quotients of Z3 x Z15 enumerated in the worked case


def read_tsv(path: Path) -> list[dict]:
    with path.open(encoding="utf-8", errors="replace") as f:
        return list(csv.DictReader(f, delimiter="\t"))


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


def open_macros() -> list[str]:
    rows = read_tsv(TYPOLOGY)
    base = {r["id"] for r in csv.DictReader(io.StringIO(nb.baseline_text("instances.csv")))
            if r["status"] == STATUS_OPEN}
    if {r["id"] for r in rows} != base:
        raise SystemExit("data/open/typology.tsv does not list exactly the open cases at the baseline: rerun A9 and recopy")
    recs: dict[str, list[dict]] = {}
    for x in read_tsv(SEARCHES):
        recs.setdefault(x["id"], []).append(x)
    for r in rows:
        r["search"] = search_class(recs[r["id"]]) if r["id"] in recs else "never"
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
                k("opentype", key + "exh", nb.fmt(sc["exh"])),
                k("opentype", key + "noproof", nb.fmt(sc["noproof"])),
                k("opentype", key + "cut", nb.fmt(sc["cut"])),
                k("opentype", key + "never", nb.fmt(sc["never"]))]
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

    # searches (decision 5d labels)
    sc = Counter(r["search"] for r in rows)
    scc = Counter(r["search"] for r in coprime)
    if scc["never"]:
        raise SystemExit("open.tex says every case with gcd(v,n) = 1 was searched; it no longer holds")
    for cls, name in (("exh", "Exh"), ("noproof", "NoProof"), ("cut", "Cut"), ("never", "Never")):
        out += [m(f"openSearch{name}", nb.fmt(sc[cls])), m(f"openSearch{name}Coprime", nb.fmt(scc[cls]))]
    out.append(m("openSearched", nb.fmt(len(rows) - sc["never"])))
    hours = [r["est_hours"] for r in rows if r["search"] == "exh"]
    bands = Counter("none" if h == "" else "small" if float(h) <= CERT_SMALL_HOURS else
                    "mid" if float(h) <= CERT_LARGE_HOURS else "large" for h in hours)
    out += [m("openCertSmallHours", str(CERT_SMALL_HOURS)), m("openCertLargeHours", str(CERT_LARGE_HOURS)),
            m("openExhCertSmall", nb.fmt(bands["small"])), m("openExhCertMid", nb.fmt(bands["mid"])),
            m("openExhCertLarge", nb.fmt(bands["large"])), m("openExhCertUnmeasured", nb.fmt(bands["none"]))]
    stage = Counter(r["stage"] for r in rows)
    out += [m("openRuleFires", nb.fmt(stage[STAGE_RULE])), m("openLeanOutside", nb.fmt(stage[STAGE_LEAN]))]

    # the worked case, recomputed from its key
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
    out += [m("wkV", str(v)), m("wkK", str(kk)), m("wkLam", str(lam)), m("wkGroup", group_tex(ms)), m("wkN", str(n)),
            m("wkSsq", str(s * s)), m("wkS", str(s)), m("wkPlus", str((kk + s) // 2)), m("wkMinus", str((kk - s) // 2)),
            m("wkExp", str(e)), m("wkOrbits", w["M_orbits"]), m("wkSplit", str(sum(math.gcd(a, e) == 1 for a in range(1, e)) // len(common.cyclic_subgroup(n, e)))),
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
