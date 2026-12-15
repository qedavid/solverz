"""The census of Section 10 against every source, with version 2.0 of Gordon's table as the reference (numbers.split):
the step from the snapshot the work started from to v2.0, the state of the table per source, the first public record of
each case, the cases open in every source, the smallest open cases and, for Appendix C, the reach of each sieve family
and their overlaps. Writes build/census.tex (macros), build/tab-smallest-open.tex (Table tab:smallest) and
data/cases.tsv (one row per case of Gordon's table). latexmk runs it after sieve.py: it reads the sieve's output
(data/sieve.tsv, data/census/open.tsv) and checks its totals against build/numbers.tex and build/sieve.tex.
Inputs: the derived source tables of data/census/ (SOURCES.md), the reviews' committed TSVs (R118, R119, R121),
data/existence/first_public.tsv as it is when this runs (which sources have each of our sets), our public records
(papers/P2/zenodo/our-records.tsv at the baseline tag: the release's rule, the user 2026-12-05), and small committed
files for what Section 10 names case by case: data/census/lists.tsv (the cases of C112, of Johnson's Theorem A, the
open twins), data/census/constants.tsv (counts taken from a review or a claim, each with its source),
data/census/compiled.tsv (the cases whose formal proof elsewhere was compiled here, R130, R131) and
data/census/written.tsv (the cases with a written proof elsewhere that we have not checked)."""
import csv
import importlib.util
import io
import math
import re
from collections import Counter
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).parent


def load(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


nb = load("p2_numbers", HERE / "numbers.py")  # not `numbers`: a stdlib module
sv = load("p2_sieve", HERE / "sieve.py")

CENSUS = HERE / "data" / "census"
REVIEWS = nb.PROBLEM / "reviews"
GORDON_V2_TSV = CENSUS / "gordon-v2.tsv"
JOHNSON_TSV = CENSUS / "johnson-v1.2.tsv"
OPEN_TSV = sv.OPEN_TSV
SIEVE_TSV = sv.SIEVE_TSV
GORDON_LOCAL = nb.GORDON_UPDATE  # numbers.py's 105 rows: checked against GORDON_V2_TSV
FIRST_PUBLIC = HERE / "data" / "existence" / "first_public.tsv"
PROOFXIV_A_TSV = REVIEWS / "R118" / "claude_cases.tsv"
PROOFXIV_B_TSV = REVIEWS / "R118" / "gpt_rows.tsv"
MASSELOT_TSV = REVIEWS / "R121" / "masselot-cases.tsv"
GOKANAKONDA_TSV = REVIEWS / "R121" / "gokanakonda-cases.tsv"
GOKANAKONDA_CERTS_TSV = REVIEWS / "R121" / "tsv" / "gokanakonda-certificates.tsv"
FOURNDRXXS_TSV = REVIEWS / "R121" / "4ndrxxs-cases.tsv"
OUR_RECORDS = "papers/P2/zenodo/our-records.tsv"  # at the baseline: per key our first push that states its answer (ours.py)
TYPOLOGY_TSV = HERE / "data" / "open" / "typology.tsv"
SEARCHES_TSV = HERE / "data" / "open" / "searches.tsv"
LISTS_TSV = CENSUS / "lists.tsv"  # list, id, source: the open cases Section 9 names (C112, Theorem A, the twins)
CONSTANTS_TSV = CENSUS / "constants.tsv"  # name, value, source: counts from a review or a claim, not recomputed here
COMPILED_TSV = CENSUS / "compiled.tsv"  # id, key, source, review, how: another source's Lean proof, compiled here
WRITTEN_TSV = CENSUS / "written.tsv"  # id, key, source, cite, where: a written proof elsewhere, not checked by us
CASES_TSV = HERE / "data" / "cases.tsv"
LITERATURE_TSV = HERE / "data" / "census" / "literature.tsv"  # sets in print before every repository (id, year, source)
SMALLEST_TEX = nb.BUILD / "tab-smallest-open.tex"
CENSUS_TEX = nb.BUILD / "census.tex"

NONE, EXISTS, OPEN = nb.NONE, nb.EXISTS, "open"
DECIDED = (NONE, EXISTS)
GORDON_VERDICT = {"Yes": EXISTS, "All": EXISTS, "No": NONE, "Open": OPEN}
GORDON_V1_OPEN = "Open"  # instances.csv `source`: "<status>@e3bf810"
GORDON_HE_WU = "He-Wu"  # v2.0's method of the rows it takes from He and Wu
GORDON_CHARACTER_SEARCH = "Character search (Gordon 2026)"  # numbers.py's gordonOwn rows
GORDON_SINGER = "Singer projection"  # data/gordon-0363d5b.tsv's comment on the sets v2.0 builds from Singer difference sets
KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")
SMALLEST_COUNT = 15  # decision D5
BANDS = [("A", 0, 100), ("B", 100, 200), ("C", 200, 300), ("D", 300, 400), ("E", 400, 500)]  # as numbers.py's openBand
PROOFXIV_A_LEAN = "Lean"  # in a tier of claude_cases.tsv
PROOFXIV_B_LITERATURE = {"eq343", "c99"}  # B's rows that rest on published nonexistence results (R118 B2)
CORRECTION_ROW = re.compile(r"^\| (N\d[^|]*)\| ([^|]*)\| ([^|]*)\| ([^|]*)\|", re.M)
CORRECTION_RULE = "Delsarte"  # the one-zero rule (C107), as against the constructions


class Lst:
    """The lists of data/census/lists.tsv. Value: the name there."""
    C112 = "c112"  # no SDS with n = 196 on Z7 x Z49 (proved on paper, R116)
    THEOREM_A = "theoremA"  # open cases where Johnson's Theorem A gives further multipliers (R120)
    TWINS = "twins"  # the open (243,177,96) cases (frame.md D12)


DOUBLING_TWIN_CASES = 2  # halved parameters of the twin prime power difference set and its complement: not in the table
PLAIN_COUNTS_TSV = nb.PROBLEM / "experiments" / "E39" / "counts.tsv"  # integer counts on the plain contraction, per case
LIST_MACRO = {Lst.C112: "sevenFortyNine", Lst.THEOREM_A: "theoremA", Lst.TWINS: "twins"}
C112_GROUP, C112_ORDER = [7, 49], 196
TWINS_PARAMS = (243, 177, 96)
# Gokanakonda's certificate cases among ours, by the criterion the sieve credits: macro stems
GOKANAKONDA_LABEL = {"thm:turyn": "Turyn", "prop:box": "Box", "thm:parity": "Parity", "thm:complement": "Complement"}


class Src:
    """The sources a case can be decided in. Value: the id in data/cases.tsv."""
    LITERATURE = "literature"  # published before the table's v1.2 (the corrections' results)
    GORDON_V1 = "gordon-v1.2"
    MASSELOT = "masselot"
    HE_WU = "he-wu"
    GOKANAKONDA = "gokanakonda"
    OURS = "ours"
    GORDON_V2 = "gordon-v2.0"
    PROOFXIV_A = "proofxiv-a"
    PROOFXIV_B = "proofxiv-b"
    JOHNSON = "johnson"
    FOURNDRXXS = "4ndrxxs"
    PAPER = "this-paper"  # ours, never pushed: first public in this paper


# Public dates (SOURCES.md). Johnson: the first version deciding the case (johnson-v1.2.tsv `first_version`).
DATE = {Src.GORDON_V1: "2026-04-24", Src.MASSELOT: "2026-08-12", Src.HE_WU: "2026-08-24", Src.GOKANAKONDA: "2026-09-13",
        Src.GORDON_V2: "2026-11-12", Src.PROOFXIV_A: "2026-11-16", Src.PROOFXIV_B: "2026-11-19",
        Src.FOURNDRXXS: "2026-11-28", Src.PAPER: "9999"}
JOHNSON_DATE = {"v1.0": "2026-11-25", "v1.1": "2026-11-29", "v1.2": "2026-12-04"}
JOHNSON_FIRST_VERSION = "v1.0"  # the dataset's first public version: its public date in Appendix C.4
JOHNSON_PREPRINTS_DATE = "2026-12-04"  # publication date of his four preprints (refs.bib: each "Version of 4 December 2026")
MONTHS = ("January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November",
          "December")
# Same-day order, as the release's (zenodo/release.py, the user 2026-12-05): ProofXiv B's version 1 (2026-11-19 00:23 UTC)
# before our push that day; ours before v2.0, ProofXiv A, Johnson and 4ndrxxs
TIE_ORDER = [Src.LITERATURE, Src.GORDON_V1, Src.MASSELOT, Src.HE_WU, Src.GOKANAKONDA, Src.PROOFXIV_B, Src.OURS,
             Src.GORDON_V2, Src.PROOFXIV_A, Src.JOHNSON, Src.FOURNDRXXS, Src.PAPER]
LITERATURE_YEAR = {"Gordon's paper": "2023", "He–Chen–Ge": "2024", CORRECTION_RULE: "1994"}  # gordon, hcg, dgs71 + ajmp94
FIRST_PUBLIC_SRC = {"fmx": {Src.LITERATURE}, "ours": {Src.OURS, Src.PAPER}, "masselot": {Src.MASSELOT}, "gokanakonda": {Src.GOKANAKONDA},
                    "proofxiv-a": {Src.PROOFXIV_A}, "johnson": {Src.JOHNSON}}  # data/existence/first_public.tsv's words
# The sources that claim verdicts, with their macro stems; the state table has those that decide cases open in v2.0
SOURCES = {Src.OURS: "ours", Src.HE_WU: "heWu", Src.GORDON_V2: "gordonVtwo", Src.MASSELOT: "masselot",
           Src.GOKANAKONDA: "gokanakonda", Src.PROOFXIV_A: "proofxivA", Src.PROOFXIV_B: "proofxivB",
           Src.JOHNSON: "johnson", Src.FOURNDRXXS: "fourndrxxs"}
OTHERS = [s for s in SOURCES if s != Src.OURS]
IN_REFERENCE = {Src.HE_WU, Src.GORDON_V2}  # version 2.0 holds their verdicts: they decide no case open there
STATE = {s: stem for s, stem in SOURCES.items() if s not in IN_REFERENCE}
CITE = {Src.HE_WU: "he-wu", Src.GORDON_V2: "gordon-db-0363d5b", Src.MASSELOT: "masselot", Src.GOKANAKONDA: "gokanakonda",
        Src.PROOFXIV_A: "proofxiv-a", Src.PROOFXIV_B: "proofxiv-b", Src.JOHNSON: "johnson-sds",
        Src.FOURNDRXXS: "4ndrxxs"}
# Table tab:state's rows (O3 of 2026-12-15): this paper first, then the others by the date of their first record
STATE_ROWS = [Src.OURS, Src.MASSELOT, Src.GOKANAKONDA, Src.PROOFXIV_A, Src.PROOFXIV_B, Src.JOHNSON, Src.FOURNDRXXS]


class Ev:
    """Evidence classes, strongest first (the order picks a case's best claim)."""
    LEAN = "lean"  # a Lean theorem (ours, or theirs: not built here)
    SET_VERIFIED = "set-verified"  # a set given, checked by an independent program (R119, R121)
    SET = "set"  # a set given, not checked here
    REPLAY = "replay"  # a replay script from the case's key (not run here)
    PAPER = "paper"  # a proof on paper
    WRITTEN = "written"  # a written proof, not checked by us (data/census/written.tsv; the user, 2026-12-05)
    COMPUTED = "computed"  # a computer search or solver proof (not checked here)
    SKETCH = "sketch"  # a sketched criterion only
    CLAIM = "claim"  # no public evidence


EVIDENCE = [Ev.LEAN, Ev.SET_VERIFIED, Ev.SET, Ev.REPLAY, Ev.PAPER, Ev.WRITTEN, Ev.COMPUTED, Ev.SKETCH, Ev.CLAIM]
EV_MACRO = {Ev.LEAN: "Lean", Ev.SET_VERIFIED: "SetVerified", Ev.SET: "Set", Ev.REPLAY: "Replay", Ev.PAPER: "Paper",
            Ev.WRITTEN: "Written", Ev.COMPUTED: "Computed", Ev.SKETCH: "Sketch", Ev.CLAIM: "Claim"}
EV_TEXT = {Ev.LEAN: "Lean", Ev.SET_VERIFIED: "set, checked here", Ev.SET: "set", Ev.REPLAY: "replay script",
           Ev.PAPER: "proof on paper", Ev.WRITTEN: "written proof, not checked here", Ev.COMPUTED: "computation",
           Ev.SKETCH: "sketch", Ev.CLAIM: "no public evidence"}
# typology.py's structural types: short text for Table tab:smallest
TYPE_TEXT = {
    "L1-trivial-multiplier": "trivial multiplier group",
    "L2-no-self-conjugate-prime": "no self-conjugate prime",
    "L3-self-conjugate-even": "self-conjugate, even exponents",
    "G1-two-primes-in-gcd": r"two primes divide $\gcd(v,n)$",
    "G2-p-simple": r"$p\parallel n$",
    "G3-p2-cyclic-sylow": r"$p^2\parallel n$, Sylow cyclic",
    "G4-p2-sylow-rank2": r"$p^2\parallel n$, Sylow not cyclic",
    "G5-p2b-b>=2": r"$p^{2b}\parallel n$, $b\ge2$",
    "G6-p-odd-power>=3": r"$p^e\parallel n$, $e\ge3$ odd",
}
# Table tab:smallest (O7 of 2026-12-15): each source by name, its evidence in the words of Table tab:tiers
SOURCE_NAME = {Src.MASSELOT: "Masselot", Src.GOKANAKONDA: "Gokanakonda", Src.PROOFXIV_A: "ProofXiv note",
               Src.PROOFXIV_B: "ProofXiv note", Src.JOHNSON: "Johnson", Src.FOURNDRXXS: "4ndrxxs"}
LEAN_COMPILED = "lean-compiled"  # Ev.LEAN for a case of data/census/compiled.tsv
TIER_TEXT = {LEAN_COMPILED: "formal proof, compiled here", Ev.REPLAY: "script that recomputes the case, not run here",
             Ev.WRITTEN: "written proof, not checked here", Ev.CLAIM: "claimed without public evidence"}
SEARCH_EXHAUSTIVE = "exhaustive"  # searches.tsv: kind
SEARCH_LABEL_E, SEARCH_LABEL_E_REVIEW, SEARCH_LABEL_N, SEARCH_LABEL_NONE = "E", "E$'$", "N", "--"
# Cells that numbers.py already prints: not written again (checked equal)
DUPLICATE_OF: dict[str, str] = {}


class Census:
    """data/cases.tsv's `census`: where a case stands against version 2.0."""
    OURS = "ours"  # settled here (numbers.split)
    PUBLISHED = "published"  # decided by published results
    JOHNSON = "johnson"  # decided by Johnson's sets, certified here
    NOT_SETTLED = "not-settled"  # not settled here
    DECIDED_V2 = "decided-v2.0"  # decided in version 2.0


@dataclass(frozen=True)
class Claim:
    verdict: str
    evidence: str


@dataclass(frozen=True)
class Record:
    """A dated public record of a verdict on a case."""
    date: str
    src: str
    verdict: str


def date_tex(iso: str, year: bool = True) -> str:
    """'2026-11-05' -> '5 November 2026' (or '5 November')."""
    y, mo, d = iso.split("-")
    return f"{int(d)} {MONTHS[int(mo) - 1]}" + (f" {y}" if year else "")


def read_tsv(path: Path) -> list[dict]:
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def parse(key: str) -> tuple[int, int, int, list[int]]:
    v, k, lam, ms = KEY.fullmatch(key).groups()
    return int(v), int(k), int(lam), [int(x) for x in ms.split(",")]


def group_tex(ms: list[int]) -> str:
    return r"\mathbb{Z}_{" + r"}\times\mathbb{Z}_{".join(map(str, ms)) + "}"


def case_tex(key: str) -> str:
    v, k, lam, ms = parse(key)
    return f"$({v},{k},{lam})$ in ${group_tex(ms)}$"


def size_order(key: str) -> tuple:
    v, k, lam, ms = parse(key)
    return v, k, lam, ms


def claims_by_source(rows: list[dict], he_wu: set[str]) -> dict[str, dict[str, Claim]]:
    """Source -> key -> its claim. Ours: our Solution cases; He-Wu: numbers.py's heWuSettled cases."""
    out: dict[str, dict[str, Claim]] = {s: {} for s in SOURCES}
    for r in rows:
        if r["lean"] and r["solution"]:
            out[Src.OURS][r["key"]] = Claim(r["status"], Ev.LEAN)
        if r["id"] in he_wu:
            out[Src.HE_WU][r["key"]] = Claim(r["status"], Ev.PAPER)
    for r in read_tsv(GORDON_V2_TSV):
        verdict = GORDON_VERDICT[r["status"]]
        if verdict == OPEN:
            continue
        ev = (Ev.PAPER if r["method"].startswith(GORDON_HE_WU) else Ev.COMPUTED if verdict == NONE
              else Ev.SET if r["set_stored"] == "yes" else Ev.PAPER)
        out[Src.GORDON_V2][r["key"]] = Claim(verdict, ev)
    for r in read_tsv(PROOFXIV_A_TSV):
        lean = r["theirs"] == EXISTS or PROOFXIV_A_LEAN in r["tier"]  # R118: 45 Lean sets, 1 Lean exclusion, 16 C search
        out[Src.PROOFXIV_A][r["key"]] = Claim(r["theirs"], Ev.LEAN if lean else Ev.COMPUTED)
    for r in read_tsv(PROOFXIV_B_TSV):
        out[Src.PROOFXIV_B][r["key"]] = Claim(NONE, Ev.PAPER if r["cat"] in PROOFXIV_B_LITERATURE else Ev.LEAN)
    for r in read_tsv(JOHNSON_TSV):
        if r["verdict"] != OPEN:
            out[Src.JOHNSON][r["key"]] = Claim(r["verdict"], r["evidence"])
    for r in read_tsv(WRITTEN_TSV):  # a written proof in a preprint of the source: the kind of evidence, not its correctness
        c = out[r["source"]].get(r["key"])
        assert c and c.evidence == Ev.CLAIM, (r["id"], c)
        out[r["source"]][r["key"]] = Claim(c.verdict, Ev.WRITTEN)
    for r in read_tsv(MASSELOT_TSV):  # R121: their 16 sets checked; 52 exclusions by DRAT/searches, not checked
        out[Src.MASSELOT][r["key"]] = Claim(r["their_status"], Ev.SET_VERIFIED if r["their_status"] == EXISTS
                                            else Ev.COMPUTED)
    for r in read_tsv(GOKANAKONDA_CERTS_TSV):  # the coefficient-congruence theorem (R121 checked its proof)
        out[Src.GOKANAKONDA][r["key"]] = Claim(NONE, Ev.PAPER)
    for r in read_tsv(GOKANAKONDA_TSV):
        out[Src.GOKANAKONDA][r["key"]] = Claim(r["their_status"], Ev.SET_VERIFIED if r["their_status"] == EXISTS
                                               else Ev.PAPER)
    for r in read_tsv(FOURNDRXXS_TSV):  # Lean on v4.36, not built here
        out[Src.FOURNDRXXS][r["key"]] = Claim(r["their_status"], Ev.LEAN)
    return out


def corrections() -> dict[str, str]:
    """corrections.md at the baseline: id -> the earliest year of the published result (Open in v1.2 only)."""
    out = {}
    for ids, said, _, evidence in CORRECTION_ROW.findall(nb.baseline_text("corrections.md")):
        if not said.strip().startswith(GORDON_V1_OPEN):
            continue
        (year,) = {y for name, y in LITERATURE_YEAR.items() if name in evidence}
        out.update({i: year for i in re.findall(r"N\d+", ids)})
    return out


def our_records() -> dict[str, str]:
    """Key -> the date of our first push whose state names the case's answer, by the case table or any Lean theorem
    stating it (zenodo/ours.py, as the release; at the baseline)."""
    return {r["key"]: r["date"] for r in csv.DictReader(io.StringIO(nb.baseline_text(OUR_RECORDS)), delimiter="\t")}


def first_public(r: dict, claims: dict[str, dict[str, Claim]], ours: dict[str, str], literature: dict[str, str],
                 johnson_version: dict[str, str], set_first: dict[str, set[str]]) -> Record | None:
    """The earliest public record of the case's verdict in our records (a decided case), or of any claim (an open one).
    Ours: our first push that states the answer (our_records), else this paper; same day as TIE_ORDER (the release's rule)."""
    key, status = r["key"], r["status"]
    recs = []
    if r["source"].split("@")[0] != GORDON_V1_OPEN and GORDON_VERDICT[r["source"].split("@")[0]] == status:
        recs.append(Record(DATE[Src.GORDON_V1], Src.GORDON_V1, status))
    if r["id"] in literature:
        recs.append(Record(literature[r["id"]], Src.LITERATURE, status))
    if r["lean"] and r["solution"]:
        recs.append(Record(ours[key], Src.OURS, status) if key in ours else Record(DATE[Src.PAPER], Src.PAPER, status))
    for s in OTHERS:
        c = claims[s].get(key)
        if c and c.verdict in DECIDED:
            date = JOHNSON_DATE[johnson_version[key]] if s == Src.JOHNSON else DATE[s]
            recs.append(Record(date, s, c.verdict))
    if status in DECIDED:
        recs = [x for x in recs if x.verdict == status]
    if r["id"] in set_first and status == EXISTS:  # our sets: the sources data/existence names as having it, and ours
        recs = [x for x in recs if x.src in set_first[r["id"]] | {Src.OURS, Src.PAPER}]
        assert any(x.src in set_first[r["id"]] for x in recs), f"{r['id']}: first_public.tsv names a source with no record of this set"
    return min(recs, key=lambda x: (x.date, TIE_ORDER.index(x.src))) if recs else None


def nb_factor(n: int) -> Counter:
    """The prime factorization of n."""
    out, p = Counter(), 2
    while n > 1:
        while n % p == 0:
            out[p] += 1
            n //= p
        p += 1
    return out


def search_labels() -> dict[str, str]:
    """Open case id -> E (an exhaustive search, every reduction published or in Lean), E' (an exhaustive search with a
    reduction only in our reviewed notes: opencases.review_only) or N (any other search: complete without a proof, or
    stopped at a limit; Section 9.2 labels both N); absent if never searched."""
    oc = load("p2_opencases", HERE / "opencases.py")
    out: dict[str, str] = {}
    exhaustive: dict[str, list[dict]] = {}
    for x in read_tsv(SEARCHES_TSV):
        if x["kind"] == SEARCH_EXHAUSTIVE:
            exhaustive.setdefault(x["id"], []).append(x)
        else:
            out[x["id"]] = SEARCH_LABEL_N
    for i, xs in exhaustive.items():
        out[i] = SEARCH_LABEL_E_REVIEW if oc.review_only(xs) else SEARCH_LABEL_E
    return out


def claimed_text(i: str, key: str, claims: dict[str, dict[str, Claim]], compiled: dict[str, dict]) -> str:
    """What the other sources state on a case not settled here, by name, in the words of Table tab:tiers."""
    parts = []
    for s in OTHERS:
        c = claims[s].get(key)
        if c and c.verdict in DECIDED:
            tier = LEAN_COMPILED if c.evidence == Ev.LEAN and compiled.get(i, {}).get("source") == s else c.evidence
            assert tier in TIER_TEXT, (i, s, tier)
            parts.append(rf"{SOURCE_NAME[s]}~\cite{{{CITE[s]}}}: {'set' if c.verdict == EXISTS else 'none'}, "
                         rf"{TIER_TEXT[tier]}")
        # a source that lists the case as open claims nothing
    return "; ".join(parts) or "--"


def smallest_table(open_keys: list[tuple[str, str]], claims, typology: dict[str, dict], labels: dict[str, str],
                   compiled: dict[str, dict]) -> str:
    lines = [r"\begin{tabular}{@{}llllll@{}}", r"\toprule",
             r"$(v,k,\lambda)$ & Group & $n$ & Type & Search & Other sources \\", r"\midrule"]
    for i, key in open_keys[:SMALLEST_COUNT]:
        v, k, lam, ms = parse(key)
        t = typology[i]["type"]
        lines.append(rf"$({v},{k},{lam})$ & ${group_tex(ms)}$ & {k - lam} & {TYPE_TEXT[t]} & "
                     rf"{labels.get(i, SEARCH_LABEL_NONE)} & {claimed_text(i, key, claims, compiled)} \\")
    lines += [r"\bottomrule", r"\end{tabular}"]
    return "\n".join(lines) + "\n"


def main() -> None:
    rows = list(csv.DictReader(io.StringIO(nb.baseline_text("instances.csv"))))
    by_id = {r["id"]: r for r in rows}
    by_key = {r["key"]: r for r in rows}
    opened = [r for r in rows if r["source"].startswith(GORDON_V1_OPEN)]
    he_wu = {r["id"] for r in opened if not r["lean"] and any(m in r["evidence"] for m in nb.HE_WU_MARKS)}
    split = nb.split(rows)  # version 2.0's open cases: ours, published, Johnson's, not settled here
    ours = split.ours
    ours_keys = {r["key"] for r in ours}
    solutions = [r for r in rows if r["lean"] and r["solution"]]  # all our Solutions, also where v2.0 or print decides
    reference_keys = {r["key"] for r in split.reference}
    johnson_certified = split.johnson
    open_now = [(r["id"], r["key"]) for r in read_tsv(OPEN_TSV)]  # the sieve's output: open after the flow
    assert [i for i, _ in open_now] == [r["id"] for r in split.still_open]
    open_before = {i for i, _ in open_now} | johnson_certified  # open here before Johnson's sets entered the flow
    open_before_keys = {by_id[i]["key"] for i in open_before}
    claims = claims_by_source(rows, he_wu)
    for s in OTHERS:
        assert set(claims[s]) <= set(by_key), (s, sorted(set(claims[s]) - set(by_key))[:3])

    paper = (nb.BUILD / "numbers.tex").read_text(encoding="utf-8")
    sieve_tex = (nb.BUILD / "sieve.tex").read_text(encoding="utf-8")

    def number(text: str, name: str) -> int:
        m = re.search(r"\\newcommand\{\\" + name + r"\}\{([\d{},]+)\}$", text, re.M)
        assert m, name
        return int(m.group(1).replace("{,}", ""))

    assert len(open_now) == number(paper, "stillOpen")
    assert len(ours) == number(paper, "ourRows") and len(he_wu) == number(paper, "heWuSettled")
    out: list[str] = []
    m, f = nb.macro, nb.fmt

    # --- Gordon's table: v1.2 (our instances.csv) and v2.0 (data/census/gordon-v2.tsv)
    v1 = Counter(r["source"].split("@")[0] for r in rows)
    gordon = {r["key"]: r for r in read_tsv(GORDON_V2_TSV)}
    assert set(gordon) == set(by_key), "v2.0's cases are not exactly ours (after normalizing the groups)"
    v2 = Counter(r["status"] for r in gordon.values())
    params = [parse(r["key"]) for r in rows]
    out += [m("sourceNo", f(v1["No"])), m("sourceYes", f(v1["Yes"])), m("sourceAll", f(v1["All"])),
            m("tableVmin", str(min(p[0] for p in params))), m("tableVmax", str(max(p[0] for p in params))),
            m("tableLamMin", f"${min(p[2] for p in params)}$"), m("tableLamMax", str(max(p[2] for p in params))),
            m("gordonVtwoOpen", f(v2["Open"])), m("gordonVtwoNo", f(v2["No"])), m("gordonVtwoYes", f(v2["Yes"])),
            m("gordonVtwoAll", f(v2["All"]))]
    v2_verdict = {k: GORDON_VERDICT[r["status"]] for k, r in gordon.items()}
    assert len(split.reference) == v2["Open"] == number(paper, "openAfterHeWu")
    after_he_wu = [r for r in opened if r["id"] not in he_wu]
    assert len(after_he_wu) == number(paper, "openSnapshot")
    decided_v2 = [r for r in after_he_wu if v2_verdict[r["key"]] in DECIDED]
    assert len(after_he_wu) - len(decided_v2) == len(split.reference), "the snapshot less v2.0's decisions is not v2.0's open cases"
    lean_other = [r for r in after_he_wu if r["lean"] and not r["solution"] and r["id"] not in johnson_certified]
    gordon_own = [r for r in after_he_wu if r["status"] in DECIDED and not r["lean"]]
    corr = corrections()
    assert len(corr) == number(paper, "correctionsVoneOpen") and set(corr) <= {r["id"] for r in lean_other}
    gordon_first = [r for r in lean_other if r["id"] not in corr]
    assert len(lean_other) == number(paper, "leanOther") and len(gordon_own) == number(paper, "gordonOwn")
    for r in gordon_first + gordon_own:  # decided first (or only) in v2.0, with v2.0's verdict
        assert v2_verdict[r["key"]] == r["status"], r["id"]
    assert all(gordon[r["key"]]["method"] == GORDON_CHARACTER_SEARCH for r in gordon_own)
    solution_keys = {r["key"] for r in solutions}
    decided_ours = [r for r in decided_v2 if r["key"] in solution_keys]  # our Solutions that v2.0 decides: not counted ours
    local = {r["id"]: r for r in read_tsv(GORDON_LOCAL)}
    assert set(local) == {r["id"] for r in decided_ours}, "data/gordon-0363d5b.tsv is not v2.0's decided cases of ours"
    corr_decided = [i for i in corr if v2_verdict[by_id[i]["key"]] in DECIDED]
    rule = [i for i, y in corr.items() if y == LITERATURE_YEAR[CORRECTION_RULE]]
    literature = {r["id"]: r["year"] for r in read_tsv(LITERATURE_TSV)}
    lit_decided = [i for i in literature if by_id[i]["lean"] and by_id[i]["solution"] and v2_verdict[by_id[i]["key"]] in DECIDED]
    # (v2.0 against our verdict on every case both decide: \gordonVtwoCommon, \gordonVtwoConflicts below)
    out += [m("gordonVtwoDecidedAfterHeWu", f(len(decided_v2))),
            m("gordonFirst", f(len(gordon_first))),
            m("correctionsConstr", f(len(corr) - len(rule))), m("correctionsRule", f(len(rule))),
            m("correctionsVtwoDecided", f(len(corr_decided))),
            m("correctionsStillOpen", f(len(corr) - len(corr_decided))),
            m("literatureVtwoDecided", f(len(lit_decided)))]  # sets in print among our Solutions that v2.0 also decides
    lit_open = sorted((r for r in split.published if r["id"] in literature), key=lambda r: size_order(r["key"]))
    def triples_tex(rs: list[dict]) -> str:
        items = [f"$({v},{k},{lam})$" for v, k, lam, _ in (parse(r["key"]) for r in rs)]
        return ", ".join(items[:-1]) + (" and " if len(items) > 1 else "") + (items[-1] if items else "")
    assert all(len(parse(r["key"])[3]) == 1 for r in lit_open), "the text says the open sets in print are cyclic"
    out += [m("literatureOpenList", triples_tex(lit_open)),
            m("literatureVtwoDecidedList", triples_tex(sorted((by_id[i] for i in lit_decided),
                                                              key=lambda r: size_order(r["key"])))),
            m("gordonDecidedSinger", f(sum(GORDON_SINGER in r["gordon_comment"] for r in local.values())))]
    assert len(decided_v2) == len(decided_ours) + len(gordon_first) + len(gordon_own) + len(corr_decided), \
        "a case decided in v2.0 after He and Wu is neither ours, Gordon's first, Gordon's own nor a correction"
    assert number(paper, "correctionsOpen") == len(corr) - len(corr_decided) + number(paper, "literatureOpen")

    # --- the first public record of every case (the release's rule: zenodo/ours.py, release.py)
    johnson_version = {r["key"]: r["first_version"] for r in read_tsv(JOHNSON_TSV)}
    set_first = {r["id"]: FIRST_PUBLIC_SRC[r["first_public"]] for r in read_tsv(FIRST_PUBLIC)}
    in_print = corr | literature
    mine = our_records()
    first = {r["id"]: first_public(r, claims, mine, in_print, johnson_version, set_first) for r in rows}
    first_ours = Counter(first[r["id"]].src for r in ours)
    assert all(first[r["id"]].src == Src.GORDON_V2 or r["id"] in in_print for r in gordon_first + gordon_own)  # or in print before
    assert all(first[r["id"]].src == Src.LITERATURE for r in split.published)
    # Section 10.1's history: of the cases v2.0 decides, those a Lean theorem here decides (decision 1, 2026-12-06;
    # R157 W1): settled here = our own answer (our Solutions, and the rest that is not a published result), verified
    # here = a published result checked in Lean; and those of the settled for which our repository was first
    lean_other = [r for r in decided_v2 if r["key"] not in solution_keys and by_id[r["id"]]["lean"]]
    settled_v2 = decided_ours + [r for r in lean_other if r["id"] not in in_print]
    out += [m("gordonSettledVtwo", f(len(settled_v2))),
            m("gordonVerified", f(sum(r["id"] in in_print for r in lean_other))),
            m("gordonDecidedOursFirst", f(sum(first[r["id"]].src == Src.OURS for r in settled_v2)))]

    # --- He and Wu's results, as version 1.2 against them (all of them are in version 2.0)
    he_wu_claims = [claims[Src.HE_WU][by_id[i]["key"]] for i in he_wu]
    assert not reference_keys & set(claims[Src.HE_WU]) and not reference_keys & {
        k for k, c in claims[Src.GORDON_V2].items() if c.verdict in DECIDED}
    out += [m("heWuExists", f(sum(c.verdict == EXISTS for c in he_wu_claims))),
            m("heWuNone", f(sum(c.verdict == NONE for c in he_wu_claims)))]

    # --- the state of the table, per source: the cases open in version 2.0 that it decides
    # Table tab:state splits them as Table tab:tiers does (decision 1 of 2026-12-06, R153 F1): settled here, verified
    # here (published results and Johnson's sets), not settled here (the stillOpen cases)
    verified_keys = {r["key"] for r in split.published} | {by_id[i]["key"] for i in johnson_certified}
    open_now_keys = {k for _, k in open_now}
    assert len(verified_keys) == number(sieve_tex, "sieveElsewhere") and not verified_keys & (ours_keys | open_now_keys)
    for s, stem in STATE.items():
        c = claims[s]
        dec = {k: x for k, x in c.items() if x.verdict in DECIDED}
        dec_open = {k: x for k, x in dec.items() if k in reference_keys}
        common = [k for k in dec if by_key[k]["status"] in DECIDED]
        our_open = {k: x for k, x in dec.items() if k in open_before_keys}
        ev = Counter(x.evidence for x in dec_open.values())
        ev_open = Counter(x.evidence for x in our_open.values())
        if s != Src.OURS:
            out += [m(f"{stem}Covers", f(len(dec))), m(f"{stem}Decides", f(len(dec_open))),
                    m(f"{stem}Exists", f(sum(x.verdict == EXISTS for x in dec_open.values()))),
                    m(f"{stem}None", f(sum(x.verdict == NONE for x in dec_open.values()))),
                    m(f"{stem}Common", f(len(common))),
                    m(f"{stem}Conflicts", f(sum(dec[k].verdict != by_key[k]["status"] for k in common))),
                    m(f"{stem}Overlap", f(sum(k in ours_keys for k in dec))),
                    m(f"{stem}OurOpen", f(len(our_open))),
                    m(f"{stem}OurOpenExists", f(sum(x.verdict == EXISTS for x in our_open.values()))),
                    m(f"{stem}OurOpenNone", f(sum(x.verdict == NONE for x in our_open.values())))]
            settled = sum(k in ours_keys for k in dec_open)
            verified = sum(k in verified_keys for k in dec_open)
            not_settled = sum(k in open_now_keys for k in dec_open)
            assert settled + verified + not_settled == len(dec_open), f"{s}: Table tab:state's columns do not add up"
            out += [m(f"{stem}Verified", f(verified)), m(f"{stem}NotSettled", f(not_settled))]
            out += [m(f"{stem}{EV_MACRO[e]}", f(ev[e])) for e in EVIDENCE]
            out += [m(f"{stem}OurOpen{EV_MACRO[e]}", f(ev_open[e])) for e in EVIDENCE]
            assert sum(dec[k].verdict != by_key[k]["status"] for k in common) == 0, f"{s}: a conflict with our records"
            if s == Src.MASSELOT:  # Table tab:state names only searches and SAT proofs for Masselot
                assert set(ev) <= {Ev.COMPUTED}, ev
        out.append(m(f"{stem}First", f(first_ours[s])))
    out.append(m("oursFirstPaper", f(first_ours[Src.PAPER])))
    assert sum(first_ours.values()) == len(ours) and not set(first_ours) & (IN_REFERENCE | {Src.LITERATURE})
    # dates (Table tab:state, Section 1.4, Appendix C.4; O2, O3, O8, O10 of 2026-12-15): per source the date of its first
    # record among the cases settled here; for the others it is the source's public date (SOURCES.md), checked here
    first_date = {s: min(first[r["id"]].date for r in ours if first[r["id"]].src == s) for s in STATE}
    public = {s: JOHNSON_DATE[JOHNSON_FIRST_VERSION] if s == Src.JOHNSON else DATE[s] for s in STATE if s != Src.OURS}
    assert all(first_date[s] == d for s, d in public.items()), (first_date, public)
    assert set(STATE_ROWS) == set(STATE) and STATE_ROWS[0] == Src.OURS
    assert [first_date[s] for s in STATE_ROWS[1:]] == sorted(first_date[s] for s in STATE_ROWS[1:]), "tab:state's order"
    out += [m(f"{stem}Date", date_tex(first_date[s])) for s, stem in STATE.items()]
    out.append(m("johnsonPreprintsDate", date_tex(JOHNSON_PREPRINTS_DATE)))
    # our public records (zenodo/our-records.tsv, every case we answered): the first, and the date since which most are public
    record_dates = sorted(mine.values())
    most_since = record_dates[len(record_dates) // 2]  # the median: more than half are dated up to it
    assert most_since[:4] == record_dates[0][:4] and record_dates[0] <= first_date[Src.OURS]
    out += [m("ourRecordsStart", date_tex(record_dates[0])), m("ourRecordsMostSince", date_tex(most_since, year=False))]
    # tab:state's total row: its first records add up to the cases settled here, and the sets among them
    assert first_ours[Src.PAPER] == 0 and sum(first_ours[s] for s in STATE_ROWS) == len(ours)
    # the cases settled here for which another public source has the earlier record (the Introduction, R148 O1)
    out.append(m("othersFirst", f(len(ours) - first_ours[Src.OURS] - first_ours[Src.PAPER])))
    # Johnson's dataset on the cases settled here (the Introduction, F13 of the final review): how many it decides, with
    # a Lean proof, and of which our public record is the first
    jo_ours = {k: x for k, x in claims[Src.JOHNSON].items() if k in ours_keys and x.verdict in DECIDED}
    jo_lean = sum(x.evidence == Ev.LEAN for x in jo_ours.values())
    jo_ours_first = sum(first[by_key[k]["id"]].src == Src.OURS for k in jo_ours)
    assert len(jo_ours) == number("".join(out), "johnsonOverlap") and jo_lean <= len(jo_ours)
    assert jo_ours_first <= first_ours[Src.OURS] and all(by_key[k]["status"] == x.verdict for k, x in jo_ours.items())
    out += [m("johnsonOverlapLean", f(jo_lean)), m("johnsonOverlapOursFirst", f(jo_ours_first))]
    # the same for our sets only (Section 10.3, decision 2 of 2026-12-06): {stem}SetsFirst per source
    sets_first = Counter(first[r["id"]].src for r in ours if r["status"] == EXISTS)
    out += [m(f"{stem}SetsFirst", f(sets_first[s])) for s, stem in STATE.items()]
    out.append(m("oursSetsFirstPaper", f(sets_first[Src.PAPER])))
    assert sum(sets_first.values()) == sum(r["status"] == EXISTS for r in ours)
    assert sum(sets_first[s] for s in STATE_ROWS) == number(paper, "ourExists"), "tab:state's total row (sets)"
    assert set(sets_first) <= set(STATE) | {Src.PAPER}, sets_first
    # Section 10.3 names four first records: ours, Johnson's dataset, ProofXiv note A, Gokanakonda
    assert set(sets_first) <= {Src.OURS, Src.JOHNSON, Src.PROOFXIV_A, Src.GOKANAKONDA}, sets_first
    assert len(decided_v2) == sum(not gordon[k]["method"].startswith(GORDON_HE_WU) for k in claims[Src.GORDON_V2]
                                  if by_key[k]["source"].startswith(GORDON_V1_OPEN)), "v2.0 and we split He-Wu differently"
    only_ours = [r for r in ours if not any(claims[s].get(r["key"], Claim(OPEN, "")).verdict in DECIDED for s in OTHERS)]
    out.append(m("stateOnlyOurs", f(len(only_ours))))

    # --- Johnson against ours (R119's categories, recomputed)
    jo = {r["key"]: r for r in read_tsv(JOHNSON_TSV)}
    jv = Counter(r["verdict"] for r in jo.values())
    ours_status = {k: by_key[k]["status"] for k in jo}
    out += [m("johnsonRows", f(len(jo))), m("johnsonOpenRows", f(jv[OPEN])),
            m("johnsonAgreeNone", f(sum(jo[k]["verdict"] == NONE == ours_status[k] for k in jo))),
            m("johnsonAgreeSet", f(sum(jo[k]["verdict"] == EXISTS == ours_status[k] for k in jo))),
            m("johnsonWeDecideTheyOpen", f(sum(jo[k]["verdict"] == OPEN and ours_status[k] in DECIDED for k in jo))),
            m("johnsonBothOpen", f(sum(jo[k]["verdict"] == OPEN and k in open_before_keys for k in jo)))]
    assert set(jo) == {k for k, v in v2_verdict.items() if v == OPEN}, "Johnson's cases are not v2.0's open cases"
    assert open_before_keys <= set(jo), "a case open here is not in Johnson's dataset"
    for i in johnson_certified:
        assert jo[by_id[i]["key"]]["verdict"] == EXISTS, f"{i}: certified as Johnson's set, but he gives none"

    # --- the cases open here, by the best claim of any source; open in every source
    def best(key: str) -> str | None:
        evs = [claims[s][key].evidence for s in OTHERS if key in claims[s] and claims[s][key].verdict in DECIDED]
        return min(evs, key=EVIDENCE.index) if evs else None
    best_now = Counter(best(k) for _, k in open_now)
    out += [m(f"openClaim{EV_MACRO[e]}", f(best_now[e])) for e in EVIDENCE]
    # Tables tab:tiers and tab:state print no row and no evidence kind for sketches (agenda of 2026-12-06)
    assert best_now[Ev.SKETCH] == 0 and not any(claims[s].get(k, Claim(OPEN, "")).evidence == Ev.SKETCH
                                                 and claims[s][k].verdict in DECIDED
                                                 for s in OTHERS for k in reference_keys), "a sketch: tab:tiers needs its row"
    # the sub-class of the Lean class: formal proof elsewhere, compiled here (R130, R131)
    compiled = {r["id"]: r for r in read_tsv(COMPILED_TSV)}
    for i, r in compiled.items():
        assert by_id[i]["key"] == r["key"] and claims[r["source"]].get(r["key"], Claim(OPEN, "")).evidence == Ev.LEAN, i
        assert i in open_before or by_id[i]["solution"], f"{i}: compiled here, but neither open here nor ours"
    lean_now = [i for i, k in open_now if best(k) == Ev.LEAN]
    out += [m("openClaimLeanCompiled", f(sum(i in compiled for i in lean_now))),
            m("openClaimLeanNotCompiled", f(sum(i not in compiled for i in lean_now))),
            m("compiledCases", f(len(compiled))),
            m("compiledOurs", f(sum(bool(by_id[i]["solution"]) for i in compiled)))]
    out += [m(f"{STATE[s]}OpenLeanCompiled", f(sum(compiled[i]["source"] == s for i in lean_now if i in compiled)))
            for s in (Src.JOHNSON, Src.FOURNDRXXS)]
    union = sorted(((i, k) for i, k in open_now if best(k) is None), key=lambda t: size_order(t[1]))
    out += [m("unionOpen", f(len(union))),
            m("unionOpenTriples", f(len({parse(k)[:3] for _, k in union}))),
            m("openTriples", f(len({parse(k)[:3] for _, k in open_now}))),
            m("unionOpenSmallest", case_tex(union[0][1])), m("unionOpenMinV", str(parse(union[0][1])[0])),
            m("openBelowUnionMin", f(sum(parse(k)[0] < parse(union[0][1])[0] for _, k in open_now)))]
    out += [m(f"unionOpenBand{name}", f(sum(lo <= parse(k)[0] < hi for _, k in union))) for name, lo, hi in BANDS]
    # --- two blocks of the cases not settled here: one coefficient -1 up to sign (|s| = k - 2), among those open in
    # every source; and a p-group with n a power of the same prime p
    def one_minus(key: str) -> bool:
        v, k, lam, _ = parse(key)
        s2 = k + lam * (v - 1)
        return s2 >= 0 and math.isqrt(s2) ** 2 == s2 and math.isqrt(s2) == k - 2
    def same_prime(key: str) -> bool:
        v, k, lam, _ = parse(key)
        ps = {q for q in range(2, v + 1) if v % q == 0 and all(q % d for d in range(2, math.isqrt(q) + 1))}
        if len(ps) != 1:
            return False
        q, n = ps.pop(), k - lam
        while n % q == 0:
            n //= q
        return n == 1 and k - lam > 1
    # --- Theorem thm:doubling (c) on the cases not settled here: G = Z_2 x K with |K| odd, 4 | n, 2 self-conjugate
    # modulo exp K; by the status of the halved case (|K|, (k + lambda)/4, lambda/2) in K
    status_of = {r["key"]: EXISTS if r["id"] in johnson_certified else r["status"] for r in rows}  # as in data/cases.tsv
    def halved(key: str) -> str | None:
        v, k, lam, ms = parse(key)
        if v % 4 != 2 or (k - lam) % 4 or (k + lam) % 4 or lam % 2 or any(x % 2 == 0 for x in ms[:-1]):
            return None
        e = ms[-1] // 2
        if e > 1 and not any(pow(2, j, e) == e - 1 for j in range(1, e)):
            return None
        group = ",".join(str(x) for x in [*ms[:-1], e] if x > 1) or "1"
        return f"SDS({v // 2},{(k + lam) // 4},{lam // 2},[{group}])"
    doubling = [halved(k) for _, k in open_now if halved(k)]
    doubling_status = Counter(status_of.get(h, "absent") for h in doubling)
    assert set(doubling_status) <= {EXISTS, OPEN, "absent"}, doubling_status
    assert doubling_status["absent"] == DOUBLING_TWIN_CASES, doubling_status  # the text names them: (99,49,24), (99,50,25)
    out += [m("doublingCases", f(len(doubling))), m("doublingHalvedExists", f(doubling_status[EXISTS])),
            m("doublingHalvedOpen", f(doubling_status[OPEN])),
            m("doublingHalvedKnown", f(doubling_status[EXISTS] + doubling_status["absent"])),  # B.3: 18 + 2 (R153 F2)
            m("doublingTwinCases", f(DOUBLING_TWIN_CASES))]
    assert len(doubling) == doubling_status[OPEN] + doubling_status[EXISTS] + doubling_status["absent"]
    # --- E39 (audit row 2.1), integer counts on the plain contraction: it ran in table order until it stalled, so it
    # covers every case not settled here of order below the smallest it did not reach
    plain = {r["id"]: r["verdict"] for r in read_tsv(PLAIN_COUNTS_TSV)}
    assert all(verdict == OPEN for verdict in plain.values()), "E39: integer counts on the plain contraction exclude a case"
    plain_bound = min(parse(k)[0] for i, k in open_now if i not in plain)
    out += [m("plainCountsCases", f(sum(parse(k)[0] < plain_bound for _, k in open_now))),
            m("plainCountsBound", str(plain_bound))]
    out += [m("oneMinusNotSettled", f(sum(one_minus(k) for _, k in open_now))),
            m("oneMinusOpen", f(sum(one_minus(k) for _, k in union))),
            m("openSamePrime", f(sum(same_prime(k) for _, k in open_now))),
            m("unionOpenSamePrime", f(sum(same_prime(k) for _, k in union)))]
    assert all(best(k) is not None for _, k in open_now if parse(k)[0] < parse(union[0][1])[0])
    out.append(m("fourndrxxsOnlyOurOpen", f(sum(
        k in claims[Src.FOURNDRXXS] and claims[Src.JOHNSON].get(k, Claim(OPEN, "")).verdict not in DECIDED
        for _, k in open_now))))

    # --- the smallest open cases (D5)
    typology = {r["id"]: r for r in read_tsv(TYPOLOGY_TSV)}
    assert {i for i, _ in open_now} <= set(typology), "data/open/typology.tsv misses open cases: rerun typology.py"
    open_sorted = sorted(open_now, key=lambda t: size_order(t[1]))
    SMALLEST_TEX.write_text(smallest_table(open_sorted, claims, typology, search_labels(), compiled), encoding="utf-8",
                            newline="\n")
    out.append(m("smallestOpenCount", str(SMALLEST_COUNT)))

    # --- Appendix C (supplementary): per family in sieve order, the cases its tests settle wherever it stands and those
    # no other family settles; the overlaps of the families (data/sieve.tsv)
    section_family = {sec: fam for fam, sec in sv.FAMILY_SECTION.items()}
    sieved = read_tsv(SIEVE_TSV)
    assert len(sieved) == len(ours)
    reach = Counter(section_family[x] for r in sieved for x in r["reach_families"].split(","))
    only = Counter(section_family[r["reach_families"]] for r in sieved if "," not in r["reach_families"])
    for fam in sv.Family:
        out += [m(f"sieveReach{sv.FAMILY_MACRO[fam]}", f(reach[fam])), m(f"sieveOnly{sv.FAMILY_MACRO[fam]}", f(only[fam]))]
        assert number(sieve_tex, f"sieve{sv.FAMILY_MACRO[fam]}") <= reach[fam]
    out.append(m("sieveOnlyOne", f(sum(only.values()))))
    # the overlap of the families: reached by a family but credited to an earlier one; reached by several; the pairs
    credited = {fam: number(sieve_tex, f"sieve{sv.FAMILY_MACRO[fam]}") for fam in sv.Family}
    out += [m(f"sieveEarlier{sv.FAMILY_MACRO[fam]}", f(reach[fam] - credited[fam])) for fam in sv.Family]
    reached = [sorted({section_family[x] for x in r["reach_families"].split(",")}) for r in sieved]
    out += [m("sieveSeveral", f(sum(len(x) > 1 for x in reached))), m("sieveThree", f(sum(len(x) > 2 for x in reached)))]
    assert sum(len(x) > 1 for x in reached) + sum(only.values()) == len(ours) and max(map(len, reached)) <= 3
    both = {(a, b): sum(a in x and b in x for x in reached) for a in sv.Family for b in sv.Family if a < b}
    out += [m(f"sieveBoth{sv.FAMILY_MACRO[a]}{sv.FAMILY_MACRO[b]}", f(n)) for (a, b), n in both.items()]
    # what Appendix C says in words: the largest overlap
    F = sv.Family
    assert max(both, key=both.get) == (F.CHARACTERS, F.DESCENT)

    # --- the parts of the cases decided elsewhere (Figure fig:sieve's orange bar)
    assert number(sieve_tex, "sieveElsewhere") == len(split.published) + len(johnson_certified)
    # text that depends on whether Johnson's sets are in the flow: \ifJohnsonCertified{yes}{no}
    out.append(r"\newcommand{\ifJohnsonCertified}[2]{" + ("#1" if johnson_certified else "#2") + "}\n")

    # --- the open cases: the largest order; the groups on which no pair of quotients can add to the single ones (C111 (a))
    def no_pair_group(ms: list[int]) -> bool:
        """Cyclic of order p, p^2 or pq, or Z_p x Z_p: any two distinct nontrivial proper subgroups meet in 0 and span."""
        fac = [nb_factor(x) for x in ms]
        if len(ms) == 1:
            return sum(fac[0].values()) <= 2
        return len(ms) == 2 and ms[0] == ms[1] and sum(fac[0].values()) == 1
    out += [m("openVmax", str(max(parse(k)[0] for _, k in open_now))),
            m("openNoPairGroups", f(sum(no_pair_group(parse(k)[3]) for _, k in open_now)))]

    # --- the cases Section 9 names (data/census/lists.tsv), each open here; what Johnson claims for them
    lists: dict[str, list[str]] = {}
    for r in read_tsv(LISTS_TSV):
        lists.setdefault(r["list"], []).append(r["id"])
    assert set(lists) == set(LIST_MACRO), set(lists) ^ set(LIST_MACRO)
    open_ids = {i for i, _ in open_now}
    for name, ids in lists.items():
        assert len(set(ids)) == len(ids) and set(ids) <= open_ids, (name, sorted(set(ids) - open_ids))
        stem = LIST_MACRO[name]
        jc = Counter(claims[Src.JOHNSON][by_id[i]["key"]].evidence if by_id[i]["key"] in claims[Src.JOHNSON] else OPEN
                     for i in ids)
        assert set(jc) <= {Ev.REPLAY, Ev.CLAIM, Ev.LEAN, Ev.SKETCH, Ev.WRITTEN, OPEN}, (name, jc)
        out += [m(f"{stem}Cases", f(len(ids))), m(f"{stem}JohnsonReplay", f(jc[Ev.REPLAY])),
                m(f"{stem}JohnsonClaim", f(jc[Ev.CLAIM])), m(f"{stem}JohnsonLean", f(jc[Ev.LEAN] + jc[Ev.SKETCH])),
                m(f"{stem}UnionOpen", f(sum(best(by_id[i]["key"]) is None for i in ids)))]
    for i in lists[Lst.C112]:
        v, k, lam, ms = parse(by_id[i]["key"])
        assert ms == C112_GROUP and k - lam == C112_ORDER, i
    on_c112_group = [i for i, k in open_now if parse(k)[3] == C112_GROUP and parse(k)[1] - parse(k)[2] == C112_ORDER]
    assert set(on_c112_group) == set(lists[Lst.C112]), "the open cases with n = 196 on Z7 x Z49 are not the list's"
    twins_open = [i for i, k in open_now if parse(k)[:3] == TWINS_PARAMS]
    assert set(twins_open) == set(lists[Lst.TWINS]), "the open (243,177,96) cases are not the list's"

    # --- counts taken from a review or a claim (data/census/constants.tsv)
    for r in read_tsv(CONSTANTS_TSV):
        out.append(m(r["name"], f(int(r["value"]))))
    out += lander_macros(int(next(r["value"] for r in read_tsv(CONSTANTS_TSV) if r["name"] == "landerOrbits")))

    # --- earlier public answers among our cases: Gokanakonda's certificates by the sieve's criterion; Masselot's cases
    sieve_label = {r["key"]: r["label"] for r in sieved}
    gok = Counter(sieve_label[r["key"]] for r in read_tsv(GOKANAKONDA_CERTS_TSV) if r["key"] in ours_keys)
    assert set(gok) == set(GOKANAKONDA_LABEL), set(gok) ^ set(GOKANAKONDA_LABEL)
    out += [m(f"gokanakonda{stem}", f(gok[label])) for label, stem in GOKANAKONDA_LABEL.items()]
    out.append(m("gokanakondaCertOurs", f(sum(gok.values()))))
    he_wu_keys = {by_id[i]["key"] for i in he_wu}
    mas = set(claims[Src.MASSELOT])
    out += [m("masselotHeWu", f(len(mas & he_wu_keys))), m("masselotOther", f(len(mas - he_wu_keys - ours_keys)))]

    nb.BUILD.mkdir(exist_ok=True)
    kept = []
    for line in out:  # one macro per number: drop the state-table cells numbers.py already prints, after checking them
        name = re.match(r"\\newcommand\{\\(\w+)\}", line).group(1)
        if name in DUPLICATE_OF:
            assert line.split("}{", 1)[1] == f"{number(paper, DUPLICATE_OF[name]):,}".replace(",", "{,}") + "}\n", name
        else:
            kept.append(line)
    CENSUS_TEX.write_text("".join(kept), encoding="utf-8", newline="\n")
    certified_lean = {r["id"]: r["lean"] for r in read_tsv(nb.JOHNSON_CERTIFIED) if r["id"] in johnson_certified}
    census = {r["id"]: Census.OURS for r in ours} | {r["id"]: Census.PUBLISHED for r in split.published} \
        | {i: Census.JOHNSON for i in johnson_certified} | {r["id"]: Census.NOT_SETTLED for r in split.still_open}
    write_cases(rows, claims, first, gordon, {r["id"]: r for r in sieved}, certified_lean, compiled, census)


LANDER_V, LANDER_K, LANDER_LAM = 4606, 3070, 2046  # Section 10.6 and B.3: the complement of LMS's (4606,1536,512), t = 5
LANDER_Q = (7, 47)  # the quotient Z7 x Z47 of G = Z2 x Z7^2 x Z47, kernel Z2 x Z7
LANDER_MULT = 2  # the multiplier: n = 1024 = 2^10, gcd(2, |G/Z2|) = 1


def lander_macros(orbits_expected: int) -> list[str]:
    """The (4606,3070,2046) exclusion of Section 10.6 (decision 7 of 2026-12-06, R153 F3), recomputed: the orbits of
    y -> 2y on Z7 x Z47, the two targets of Result 2.5 for the contraction (sum k, sum of squares n + |K| lambda) and
    the check that no vector constant on the orbits with entries in [0, |K|] reaches both (a set over the reachable
    (sum, sum of squares) pairs, orbit by orbit)."""
    n, kernel = LANDER_K - LANDER_LAM, LANDER_V // (LANDER_Q[0] * LANDER_Q[1])
    seen, sizes = set(), []
    for a in range(LANDER_Q[0]):
        for b in range(LANDER_Q[1]):
            if (a, b) in seen:
                continue
            orbit, y = set(), (a, b)
            while y not in orbit:
                orbit.add(y)
                y = (LANDER_MULT * y[0] % LANDER_Q[0], LANDER_MULT * y[1] % LANDER_Q[1])
            seen |= orbit
            sizes.append(len(orbit))
    sizes.sort(reverse=True)
    assert len(sizes) == orbits_expected and sum(sizes) == LANDER_V // kernel, sizes
    squares = n + kernel * LANDER_LAM
    reach = {(0, 0)}
    for size in sizes:  # coefficient c on an orbit of this size adds (size c, size c^2)
        reach = {(s + size * c, q + size * c * c) for s, q in reach for c in range(kernel + 1)
                 if s + size * c <= LANDER_K and q + size * c * c <= squares}
    assert (LANDER_K, squares) not in reach, "a bounded vector meets both targets: Section 10.6 is wrong"
    counts = Counter(sizes)
    times = {1: "", 2: " twice", 3: " three times", 4: " four times"}
    parts = [f"${s}${times[c]}" for s, c in sorted(counts.items(), reverse=True)]
    m, f = nb.macro, nb.fmt
    return [m("landerKernel", f(kernel)), m("landerN", f(n)), m("landerSquares", f(squares)),
            m("landerOrbitSizes", ", ".join(parts[:-1]) + " and " + parts[-1])]


def write_cases(rows, claims, first, gordon, sieved, certified_lean, compiled, census) -> None:
    """data/cases.tsv (D8): one row per case of Gordon's table, in our id order. `census`: where the case stands against
    version 2.0 (Census; empty where v2.0 lists it as decided and version 1.2 did too)."""
    cols = ["id", "key", "gordon_v1.2", "gordon_v2.0", "status", "lean", "solution", "sieve_family", "sieve_criterion",
            "first_public", "first_public_date", "claims", "compiled_here", "census"]
    lines = ["\t".join(cols)]
    for r in rows:
        s = sieved.get(r["id"])
        fp = first[r["id"]]
        status, lean = (EXISTS, certified_lean[r["id"]]) if r["id"] in certified_lean else (r["status"], r["lean"])
        cl = ";".join(f"{src}:{claims[src][r['key']].verdict}:{claims[src][r['key']].evidence}"
                      for src in OTHERS if r["key"] in claims[src])
        where = census.get(r["id"], Census.DECIDED_V2 if r["source"].startswith(GORDON_V1_OPEN) else "")
        lines.append("\t".join([r["id"], r["key"], r["source"].split("@")[0], gordon[r["key"]]["status"], status, lean,
            r["solution"], s["family"] if s else "",
            s["criterion"] if s else "", fp.src if fp else "", fp.date if fp and fp.src != Src.PAPER else "", cl,
            f"{compiled[r['id']]['source']}:{compiled[r['id']]['review']}" if r["id"] in compiled else "", where]))
    CASES_TSV.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
