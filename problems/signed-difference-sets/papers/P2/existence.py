"""Writes the existence side of the paper into build/ from data/existence/ (the A8 work of 2026-11-28, refreshed for
p2-baseline-4 with the four Z110 sets, drafts/c7-log.md) and data/gordon-0363d5b.tsv: build/existence.tex (macros),
build/existence-methods.tex (sets per method), build/existence-credits.tex (known constructions behind our sets),
build/existence-triples.tex (the parameter triples with their groups), build/existence-nonmult.tex (the sets with a
non-multiplier). Our sets are those numbers.split counts as ours (open in version 2.0 of Gordon's table, not in print);
data/existence/ keeps every set we verified, and the sets v2.0 or print decides leave the tables. The first public
record of each set is census.py's (data/cases.tsv). latexmk runs it after census.py; it checks numbers.py's count of our
sets. The structure counts are computed here, not Lean-checked. Every table and list is written in a fixed order."""
import collections
import csv
import importlib.util
import io
import math
import re
from pathlib import Path

HERE = Path(__file__).parent
_spec = importlib.util.spec_from_file_location("p2_numbers", HERE / "numbers.py")  # not `numbers`: a stdlib module
nb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(nb)
DATA = HERE / "data" / "existence"
GORDON_UPDATE = HERE / "data" / "gordon-0363d5b.tsv"
CASES_TSV = HERE / "data" / "cases.tsv"  # census.py's output: the first public record of every case
BUILD = HERE / "build"

EXISTS = "exists"
YES = "yes"
SIGNED = "signed"
OTHER_SUPPORT = "other"
NO_PART = "-"
OBJECT_NONE = "—"
TRIVIAL_M = "1"
FLAG = "1"
MINUS1_IDENTITY = "trivial"  # structure.tsv minus1_mult when exp G = 2: -1 is the identity, so a multiplier
SEP_CLASSES = "; "
TRANSFER_REACH = 330  # R111 3c: cases the transfer theorem reaches from a set stored for another group (scratch/transfer scans)
TRANSFER_EXPLAINS = 116  # R111 3c: of the transfer-class sets, those the theorem reaches from another group's set
OURS_MACRO = "ourExists"  # numbers.py: our sets at the baseline tag
FIRST_OURS, FIRST_A, FIRST_JOHNSON = "ours", "proofxiv-a", "johnson"  # first_public.tsv: the first public record of a set
FIRST_MASSELOT, FIRST_GOKANAKONDA = "masselot", "gokanakonda"  # R121: Masselot 2026-08-12, Gokanakonda 2026-09-13
# a triple goes to the first source in this order that has a set of it: Masselot, Gokanakonda, ours (public 2026-11-05 to
# 11-19; ranked before [A] as in drafts/c7-log.md), ProofXiv A (2026-11-16), Johnson (2026-11-25)
FIRST_FMX = "fmx"  # Feng, Momihara and Xiang 2016, Table 1 and Section 4.3 (drafts/source-check.md X1, X2, X4; the user's decision)
FIRST_ORDER = (FIRST_FMX, FIRST_MASSELOT, FIRST_GOKANAKONDA, FIRST_OURS, FIRST_A, FIRST_JOHNSON)  # same-day order
# census.py's first-public sources (data/cases.tsv) -> the words above
FIRST_OF_CENSUS = {"literature": FIRST_FMX, "masselot": FIRST_MASSELOT, "gokanakonda": FIRST_GOKANAKONDA,
                   "ours": FIRST_OURS, "this-paper": FIRST_OURS, "proofxiv-a": FIRST_A, "johnson": FIRST_JOHNSON}
PAPER_DATE = "9999"  # a set first public in this paper

# method class in methods.tsv -> (macro key, table name); grouped as in the table
LEAN, KNOWN, SEARCH = "lean", "known", "search"
GROUP_TITLE = {
    LEAN: "Constructions (general theorems)",
    KNOWN: "Known constructions and frameworks, applied or carried over",
    SEARCH: "Searches",
}
CLASSES = [
    (LEAN, "P - {0} of a partial difference set", "pds",
     r"$P-[0]$ of a partial difference set (Result~\ref{thm:pds})"),
    (LEAN, "signed combination of a relative difference set", "rds",
     r"Signed combinations of a relative difference set (Theorems~\ref{thm:rdsminus}, \ref{thm:rdscomb})"),
    (LEAN, "doubling with a weighing matrix (ALMNR 2006 Thm 2.3, extended)", "doubling",
     r"Doubling with a weighing matrix (Theorem~\ref{thm:doubling})"),
    (KNOWN, "He-Chen-Ge product construction (Thm 4.1), at m = 1 or transported", "hcg",
     r"He, Chen and Ge's product construction, at $m = 1$ or transported"),
    (KNOWN, "three-valued Gauss periods (FMX 2015)", "fmx", r"Three-valued Gauss periods~\cite{fmx}"),
    (KNOWN, "cyclotomy (cyclotomic classes, generalized and semilinear cyclotomy)", "cyclotomy",
     "Cyclotomic, generalized cyclotomic and semilinear cyclotomic classes"),
    (KNOWN, "Singer + Ipatov + Legendre combination (family S)", "singeripatov",
     "A Singer set, an Ipatov sequence and the Legendre symbol"),
    (SEARCH, "transfer through a quotient (index 2: Dillon's trick)", "transfer", "Transfer through a quotient"),
    (SEARCH, "signed building set of index 3 (integer program on the pieces)", "building",
     r"Signed covering extended building sets (Example~\ref{ex:twins})"),
    (SEARCH, "orbit ansatz under a prescribed automorphism group (spectral meet in the middle)", "orbit",
     "Orbit sets under a prescribed automorphism group"),
    (SEARCH, "channel join", "join", "Joins of twisted contractions"),
    (SEARCH, "norm-equation lists with a spectral decision", "norm", r"Solutions of $\alpha\bar\alpha = n$ for the character values"),
    (SEARCH, "block structures (libraries, line-block and cylinder families, block switching, block MILP)", "block",
     "Block structures"),
    (SEARCH, "exhaustive backtracking search", "exhaustive", "Exhaustive search"),
    (SEARCH, "spectral annealing", "annealing", r"Simulated annealing on $|\chi(D)|^2$"),
    (SEARCH, "search on multiplier orbits", "multorbit", "Search on the orbits of a multiplier group"),
    (SEARCH, "iterated projections (RRR) or integer program on the spectrum", "rrr",
     "Alternating projections, or an integer program, on the character values"),
    (SEARCH, "product with a weighing element, coset switch", "weighprod",
     "Product with a weighing element; coset switch"),
    (SEARCH, "inertia descent (weighing circulant + coset lift)", "inertia", r"Search guided by Theorem~\ref{thm:inertia}"),
    (SEARCH, "fibre transfer to another complement of the same order", "fibre", "Transfer of fibres to another complement"),
]
# the methods' names in the note of tab:methods on the sets that Gordon's table also decides (by table key)
GORDON_NOTE_NAME = {"hcg": "He, Chen and Ge's product construction", "exhaustive": "exhaustive search",
                    "multorbit": "the search on the orbits of a multiplier group"}
# sub-counts of the transfer class, by the quotient named in the method text
TRANSFER_KINDS = [("transferTwo", "cyclic quotient of order 2"), ("transferThree", "cyclic quotient of order 3"),
                  ("transferFour", "cyclic quotient of order 4"), ("transferNoncyclic", "non-cyclic quotient"),
                  ("transferSeven", "m = 7")]
SOLUTION_RDS_MINUS, SOLUTION_RDS_COMB = "Z21", "Z23"  # Theorem rdsminus / rdscomb sets
TOWER = "Fourier-side tower"  # a method that produced only sets another method produced first: no row of tab:methods
GORDON_SINGER = "Singer projection"  # Gordon's comment for the sets his update builds from Singer difference sets
HE_WU_TRIPLE = (64, 22, 6)  # the parameters of He and Wu's Thm 5.3 at m = 3; our sets with them not from a PDS
DAGGER = r"\textsuperscript{$\dagger$}"
STAR = r"$^\ast$"
RAGGED = r"{\raggedright "  # opens a ragged table cell; closed by \par}


def fmt(n: int) -> str:
    return f"{n:,}".replace(",", "{,}")


def macro(name: str, value: str) -> str:
    return f"\\newcommand{{\\{name}}}{{{value}}}\n"


def keyed(prefix: str, key: str, value: str) -> str:
    return f"\\expandafter\\def\\csname {prefix}{key}\\endcsname{{{value}}}\n"


def read(path: Path) -> list[dict]:
    with path.open(encoding="utf-8") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def shape_of(name: str) -> list[int]:
    """'C2 x C2 x C4' or 'C2xC2xC4' -> [2, 2, 4]."""
    return [int(x) for x in re.findall(r"C(\d+)", name)]


def group_tex(shape: list[int]) -> str:
    """[2, 2, 4, 4] -> $\\mathbb{Z}_{2}^{2}\\times\\mathbb{Z}_{4}^{2}$."""
    parts = []
    for a, c in sorted(collections.Counter(shape).items()):
        parts.append(rf"\mathbb{{Z}}_{{{a}}}" + (f"^{{{c}}}" if c > 1 else ""))
    return "$" + r"\times".join(parts) + "$"


def triple_tex(v, k, lam) -> str:
    return f"$({v},{k},{lam})$"


def exponent(shape: list[int]) -> int:
    return math.lcm(*shape)


def baseline_sets() -> int:
    """Our sets at the baseline tag, as numbers.py wrote them into build/numbers.tex."""
    text = (BUILD / "numbers.tex").read_text(encoding="utf-8")
    value = re.search(r"\\newcommand\{\\" + OURS_MACRO + r"\}\{([^}]*(?:\{,\}[^}]*)*)\}", text).group(1)
    return int(re.sub(r"\D", "", value))


def by_params(r: dict) -> tuple:
    """Sort key of a row with v, k, lam and group: by parameters, then by group."""
    return int(r["v"]), int(r["k"]), int(r["lam"]), shape_of(r["group"])


def main() -> None:
    rows = list(csv.DictReader(io.StringIO(nb.baseline_text("instances.csv"))))
    status = {r["id"]: r["status"] for r in rows}
    ours = {r["id"] for r in nb.split(rows).ours if r["status"] == EXISTS}
    stored = read(DATA / "methods.tsv")  # every set we verified
    assert ours <= {r["id"] for r in stored}, "our sets without a row in data/existence/methods.tsv"
    methods = [r for r in stored if r["id"] in ours]
    triples = read(DATA / "triples.tsv")
    structure = {r["object"]: r for r in read(DATA / "structure.tsv")}
    primes = read(DATA / "prime_detail.tsv")
    credits = read(DATA / "credits.tsv")
    gordon_rows = [r for r in read(GORDON_UPDATE) if r["our_status"] == EXISTS and r["id"] in ours]
    gordon = {r["id"] for r in gordon_rows}  # empty: version 2.0's decisions are not ours (kept for the notes)
    by_id = {r["id"]: r for r in methods}
    cls = {c: (grp, key, name) for grp, c, key, name in CLASSES}
    unknown = {r["method_class"] for r in methods} - set(cls)
    assert not unknown, f"method classes without a table row: {unknown}"
    assert len(methods) == len(by_id) == baseline_sets(), "data/existence/ is not at the baseline of numbers.py"
    census = {r["id"]: r for r in read(CASES_TSV) if r["id"] in ours}
    first = {i: FIRST_OF_CENSUS[r["first_public"]] for i, r in census.items()}
    first_date = {i: r["first_public_date"] or PAPER_DATE for i, r in census.items()}
    assert set(first) == set(by_id) and set(first.values()) <= set(FIRST_ORDER)
    BUILD.mkdir(exist_ok=True)
    out = []

    # --- sets per method
    taken = collections.Counter(r["method_class"] for r in methods)
    found = collections.Counter()
    for r in methods:
        found[r["method_class"]] += 1
        for c in filter(None, r["also_classes"].split(SEP_CLASSES)):
            if c in cls and c != r["method_class"]:
                found[c] += 1
    gordon_by = collections.Counter(by_id[i]["method_class"] for i in gordon)
    tower = sum(TOWER in r["also_classes"].split(SEP_CLASSES) for r in methods)
    assert TOWER not in cls and not taken[TOWER] and tower, "the tower method has a row of its own now"
    out.append(macro("exTowerFound", fmt(tower)))
    he_wu = [r for r in methods if (int(r["v"]), int(r["k"]), int(r["lam"])) == HE_WU_TRIPLE]
    out += [macro("exHeWuOther", fmt(sum(cls[r["method_class"]][1] != "pds" for r in he_wu)))]
    out += [macro("exFirstOurs", fmt(sum(w == FIRST_OURS for w in first.values()))),
            macro("exFirstA", fmt(sum(w == FIRST_A for w in first.values()))),
            macro("exFirstFmx", fmt(sum(w == FIRST_FMX for w in first.values()))),
            macro("exFirstJohnson", fmt(sum(w == FIRST_JOHNSON for w in first.values()))),
            macro("exFirstMasselot", fmt(sum(w == FIRST_MASSELOT for w in first.values()))),
            macro("exFirstGokanakonda", fmt(sum(w == FIRST_GOKANAKONDA for w in first.values()))),
            macro("exFirstOthers", fmt(sum(w != FIRST_OURS for w in first.values())))]  # another source first (R148 O1)
    assert TRANSFER_EXPLAINS <= sum(cls[r["method_class"]][1] == "transfer" for r in methods)
    out += [macro("exTransferReach", fmt(TRANSFER_REACH)), macro("exTransferExplains", fmt(TRANSFER_EXPLAINS))]
    out += [macro("exSets", fmt(len(methods))),
            macro("exSetsCyclic", fmt(sum(r["cyclic"] == YES for r in methods))),
            macro("exGordonDecided", fmt(len(gordon))),
            macro("exGordonSinger", fmt(sum(GORDON_SINGER in r["gordon_comment"] for r in gordon_rows))),
            macro("exMethods", fmt(len(taken)))]
    out += [r"\providecommand{\excount}[1]{\csname excount#1\endcsname}" + "\n"]
    for c, (grp, key, name) in cls.items():
        out.append(keyed("excount", key, fmt(taken[c])))
        out.append(keyed("excount", key + "Found", fmt(found[c])))
    transfer = [r for r in methods if cls[r["method_class"]][1] == "transfer"]
    for key, needle in TRANSFER_KINDS:
        out.append(keyed("excount", key, fmt(sum(needle in r["method"] for r in transfer))))
    sol = collections.Counter(r["solution"] for r in methods)
    out += [keyed("excount", "rdsMinus", fmt(sol[SOLUTION_RDS_MINUS])),
            keyed("excount", "rdsComb", fmt(sol[SOLUTION_RDS_COMB]))]
    for grp in (LEAN, KNOWN, SEARCH):
        out.append(keyed("excount", "group" + grp, fmt(sum(taken[c] for c, v in cls.items() if v[0] == grp))))

    body = []
    for grp in (LEAN, KNOWN, SEARCH):
        body.append(rf"\multicolumn{{3}}{{@{{}}l}}{{\emph{{{GROUP_TITLE[grp]}}}}}\\")
        for c, (g, key, name) in cls.items():
            if g == grp and (taken[c] or found[c]):  # a method whose sets all left (in print, or in v2.0) goes
                body.append(f"\\quad {name} & {fmt(taken[c])} & {fmt(found[c])}\\\\")
    body.append(r"\midrule")
    body.append(f"All & {fmt(len(methods))} & \\\\")
    missing_note = [cls[c][1] for c in gordon_by if cls[c][1] not in GORDON_NOTE_NAME]
    assert not missing_note, f"methods with sets that Gordon's table decides, without a name for the note: {missing_note}"
    gordon_note = [f"{fmt(gordon_by[c])} from {GORDON_NOTE_NAME[key]}" for c, (g, key, name) in cls.items() if gordon_by[c]]
    gordon_note = (", ".join(gordon_note[:-1]) + " and " + gordon_note[-1] if len(gordon_note) > 1
                   else gordon_note[0] if gordon_note else "")
    gordon_note = (r""" Version~2.0 of Gordon's table (12 November 2026) also decides """ + fmt(len(gordon))
                   + r""" of the sets~\cite{gordon-db-0363d5b}: """ + gordon_note + ".") if gordon else ""
    (BUILD / "existence-methods.tex").write_text(r"""% generated by existence.py from data/existence/methods.tsv; do not edit
\begingroup\small
\begin{longtable}{@{}p{0.7\textwidth}rr@{}}
\caption{The sets of this paper by method.}\label{tab:methods}\\
\toprule
Method & Sets & Found\\
\midrule
\endfirsthead
\toprule
Method & Sets & Found\\
\midrule
\endhead
""" + "\n".join(body) + r"""
\bottomrule
\multicolumn{3}{@{}p{0.95\textwidth}@{}}{\footnotesize Sets: the sets credited to the method. Found: the sets the method
produced, including those another method produced first.""" + gordon_note + r"""}
\end{longtable}
\endgroup
""", encoding="utf-8", newline="\n")

    # --- credits
    rows, credited = [], set()
    for c in credits:
        assert not c["construction"].lower().startswith("the same"), f"credit {c['key']}: name the construction (R153 F12)"
        ids = c["ids"].split()
        missing = [i for i in ids if i not in by_id]
        assert not missing, f"credit {c['key']}: not our sets {missing}"
        credited |= set(ids)
        sets = r"\newline ".join(
            triple_tex(by_id[i]["v"], by_id[i]["k"], by_id[i]["lam"]) + " in " + group_tex(shape_of(by_id[i]["group"]))
            + (DAGGER if i in gordon else "")
            for i in sorted(ids, key=lambda i: by_params(by_id[i])))
        rows.append(f"{RAGGED}{sets}\\par}} & {RAGGED}{c['construction']}\\par}} & {RAGGED}{c['ours']}\\par}}\\\\")
    out += [macro("exCredited", fmt(len(credited))), macro("exCreditRows", fmt(len(credits)))]
    (BUILD / "existence-credits.tex").write_text(r"""% generated by existence.py from data/existence/credits.tsv and methods.tsv; do not edit
\begingroup\small
\begin{longtable}{@{}p{0.24\textwidth}p{0.41\textwidth}p{0.28\textwidth}@{}}
\caption{Constructions in print behind the sets of this paper.}\label{tab:credits}\\
\toprule
Sets & Construction & In this paper\\
\midrule
\endfirsthead
\toprule
Sets & Construction & In this paper\\
\midrule
\endhead
""" + "\n\\addlinespace\n".join(rows) + r"""
\bottomrule
\multicolumn{3}{@{}p{0.95\textwidth}@{}}{\footnotesize """ + (r"""$^\dagger$\,Also decided by version~2.0 of Gordon's table
(12 November 2026)~\cite{gordon-db-0363d5b}. """ if gordon else "") + r"""Lean checks every set. Where a set is also in
another source, Table~\ref{tab:state} and \texttt{papers/P2/data/cases.tsv} give which record was public first.}
\end{longtable}
\endgroup
""", encoding="utf-8", newline="\n")

    # --- triples
    def groups_of(cell: str):
        """'C3 x C3 x C3 (N61); C3 x C9 (N62)' -> [([3, 3, 3], 'N61'), ([3, 9], 'N62')]."""
        return [(shape_of(g), i) for g, i in re.findall(r"([C\d x]+) \((N\d+)\)", cell)]

    trows, elsewhere = [], []
    first_by = {w: [] for w in FIRST_ORDER}  # triples without a set elsewhere in the table, by the first public source
    assert triples == sorted(triples, key=lambda t: (int(t["v"]), int(t["k"]), int(t["lambda"])))
    OUR_COL, OTHER_COL = "our_groups (row)", "exists_not_ours_on (row: status exists, no Solution of ours)"
    kept = []
    for t in triples:  # triples.tsv lists every set we verified: the sets not ours move to the other column
        listed = groups_of(t[OUR_COL])
        assert all(status[i] == EXISTS for _, i in listed), t
        ours_t = [(s, i) for s, i in listed if i in by_id]
        if ours_t:
            kept.append((t, ours_t, groups_of(t[OTHER_COL]) + [(s, i) for s, i in listed if i not in by_id]))
    for t, ours_t, other in kept:
        if other:
            elsewhere.append(t)
        else:  # no set in the table: whose set was public first (the earliest record; same day in the order FIRST_ORDER)
            i = min((i for _, i in ours_t), key=lambda i: (first_date[i], FIRST_ORDER.index(first[i])))
            first_by[first[i]].append(t)
        gs = ", ".join(group_tex(s) + (DAGGER if i in gordon else "") for s, i in ours_t)
        trows.append(f"{t['v']} & {t['k']} & {t['lambda']}{STAR if other else ''} & {t['n']} & {gs}\\\\")
    assert sum(len(ours_t) for _, ours_t, _ in kept) == len(methods)
    new_gordon = sum(not other and any(i in gordon for _, i in ours_t) for _, ours_t, other in kept)
    triples = [t for t, ours_t, _ in kept]
    cyclic_among = {id(t): any(len(s) == 1 for s, _ in ours_t) for t, ours_t, _ in kept}
    lam_neg = sum(int(t["lambda"]) < 0 for t in triples)
    admits_ds = sum(int(t["k"]) * (int(t["k"]) - 1) == int(t["lambda"]) * (int(t["v"]) - 1) for t in triples)
    out += [macro("exTriples", fmt(len(triples))),
            macro("exTriplesNew", fmt(len(triples) - len(elsewhere))),
            macro("exTriplesNewGordon", fmt(new_gordon)),
            macro("exTriplesFirstOurs", fmt(len(first_by[FIRST_OURS]))),
            macro("exTriplesFirstElsewhere", fmt(sum(len(v) for w, v in first_by.items() if w != FIRST_OURS))),
            macro("exTriplesFirstFmx", fmt(len(first_by[FIRST_FMX]))),
            macro("exTriplesFirstMasselot", fmt(len(first_by[FIRST_MASSELOT]))),
            macro("exTriplesFirstMasselotList",
                  ", ".join(triple_tex(t["v"], t["k"], t["lambda"]) for t in first_by[FIRST_MASSELOT])),
            macro("exTriplesFirstGokanakonda", fmt(len(first_by[FIRST_GOKANAKONDA]))),
            macro("exTriplesFirstGokanakondaList",
                  ", ".join(triple_tex(t["v"], t["k"], t["lambda"]) for t in first_by[FIRST_GOKANAKONDA])),
            macro("exTriplesFirstA", fmt(len(first_by[FIRST_A]))),
            macro("exTriplesFirstAList", ", ".join(triple_tex(t["v"], t["k"], t["lambda"]) for t in first_by[FIRST_A])),
            macro("exTriplesFirstJohnson", fmt(len(first_by[FIRST_JOHNSON]))),
            macro("exTriplesElsewhere", fmt(len(elsewhere))),
            macro("exTriplesElsewhereList", ", ".join(triple_tex(t["v"], t["k"], t["lambda"]) for t in elsewhere)),
            macro("exTriplesCyclic", fmt(sum(cyclic_among[id(t)] for t in triples))),
            macro("exTriplesNegLam", fmt(lam_neg)),
            macro("exTriplesAdmitDS", fmt(admits_ds))]
    assert admits_ds == 0 and lam_neg == 0, "the text says no triple admits an ordinary DS or has lambda < 0"
    # Appendix C.4 (O6, O10 of 2026-12-15) names four first records of the new triples: ours, Johnson, Gokanakonda, [A]
    assert not first_by[FIRST_FMX] and not first_by[FIRST_MASSELOT], "C.4 names no other first record of a new triple"
    assert sum(len(v) for v in first_by.values()) == len(triples) - len(elsewhere)
    assert all(int(t["lambda"]) > 0 for t in triples), "the text says lambda > 0 for all our sets"
    (BUILD / "existence-triples.tex").write_text(r"""% generated by existence.py from data/existence/triples.tsv; do not edit
\begingroup\footnotesize
\begin{longtable}{@{}rrrrp{0.72\textwidth}@{}}
\caption{Parameters of the sets of this paper and the groups that carry them.}\label{tab:triples}\\
\toprule
$v$ & $k$ & $\lambda$ & $n$ & Groups\\
\midrule
\endfirsthead
\toprule
$v$ & $k$ & $\lambda$ & $n$ & Groups\\
\midrule
\endhead
""" + "\n".join(trows) + r"""
\bottomrule
\multicolumn{5}{@{}p{0.95\textwidth}@{}}{$^\ast$\,A set with these parameters is also known on another group.""" + (r"""
$^\dagger$\,Also decided by version~2.0 of Gordon's table (12 November 2026)~\cite{gordon-db-0363d5b}.""" if gordon else "") + r"""}
\end{longtable}
\endgroup
""", encoding="utf-8", newline="\n")

    # --- structure of our stored sets (computed, not Lean-checked)
    S = [structure[r["object"]] for r in methods if r["object"] in structure]
    assert all(r["object"] in structure or r["object"] == OBJECT_NONE for r in methods)
    ours_obj = {s["object"] for s in S}
    assert all(s["valid"] == FLAG for s in S)
    m_trivial = sum(s["M_size"] == TRIVIAL_M for s in S)
    # -1 is a multiplier, also where it is the identity (exp G = 2): Johnsen's theorems do not exclude that case
    minus1 = [s for s in S if s["minus1_mult"] in (FLAG, MINUS1_IDENTITY)]
    minus1_identity = [s for s in minus1 if s["minus1_mult"] == MINUS1_IDENTITY]
    assert all(set(shape_of(s["group"])) == {2} for s in minus1_identity)
    # Johnsen 1964 for ordinary abelian DS with -1 a multiplier: Thm 3.1 (v, lambda even), Cor 3.6 (Sylow 2-subgroup
    # not cyclic), Thm 3.4 (n = m^2, m | gcd(v, k, lambda)), Thm 3.5 (2^s1 >= k/lambda + 1, s1 the 2-rank)
    j_parity = j_gcd = j_rank = j_rank_only = 0
    for s in minus1:
        v, k, lam = int(s["v"]), int(s["k"]), int(s["lam"])
        assert k < v - 1 and lam > 0
        sh = shape_of(s["group"])
        s1 = sum(a % 2 == 0 for a in sh)
        if v % 2 == 0 and lam % 2 == 0 and s1 >= 2:
            j_parity += 1
        m = math.isqrt(k - lam)
        gcd_fails = m * m != k - lam or math.gcd(v, k, lam) % m != 0
        rank_fails = 2 ** s1 < k / lam + 1
        j_gcd += gcd_fails
        j_rank += rank_fails
        j_rank_only += rank_fails and not gcd_fails
    assert j_rank_only == 0, "the text says every rank failure is also a gcd failure"
    coprime = [s for s in S if s["mcf_ok"] != ""]
    # the text says "all" for these three
    assert all(s["kind"] == SIGNED for s in S) and j_parity == len(minus1)
    assert all(s["mcf_ok"] == "True" for s in coprime)
    no_feature = sum(s["M_size"] == TRIVIAL_M and s["plus_part"] == NO_PART and s["support"] == OTHER_SUPPORT for s in S)
    out += [macro("exStored", fmt(len(S))),
            macro("exSigned", fmt(sum(s["kind"] == SIGNED for s in S))),
            macro("exMTrivial", fmt(m_trivial)),
            macro("exMNontrivial", fmt(len(S) - m_trivial)),
            macro("exMinusOne", fmt(len(minus1))),
            macro("exMinusOneIdentity", fmt(len(minus1_identity))),
            macro("exJohnsenParity", fmt(j_parity)),
            macro("exJohnsenGcd", fmt(j_gcd)),
            macro("exJohnsenRank", fmt(j_rank)),
            macro("exCoprime", fmt(len(coprime))),
            macro("exMcFarlandHolds", fmt(sum(s["mcf_ok"] == "True" for s in coprime))),
            macro("exNoFeature", fmt(no_feature))]
    # multiplier-conjecture analogue: every prime p | n with p not dividing v (p not 1 mod exp G) is a multiplier
    P = [p for p in primes if p["object"] in ours_obj]
    pop = sorted({p["object"] for p in P}, key=lambda o: by_params(structure[o]))
    fails = sorted({p["object"] for p in P if p["multiplier"] != FLAG}, key=lambda o: by_params(structure[o]))
    fails_coprime = [o for o in fails if structure[o]["gcd_v_n"] == "1"]
    fmt_pop = sorted({p["object"] for p in P if p["p_gt_abs_lam"] == FLAG}, key=lambda o: by_params(structure[o]))
    fmt_fail = [o for o in fails if any(p["object"] == o and p["p_gt_abs_lam"] == FLAG and p["multiplier"] != FLAG
                                        for p in P)]
    two = [p for p in P if p["p"] == "2"]
    odd = [p for p in P if p["p"] != "2"]

    def listing(objs):
        items = [triple_tex(structure[o]["v"], structure[o]["k"], structure[o]["lam"]) + " in "
                 + group_tex(shape_of(structure[o]["group"])) for o in objs]
        return ", ".join(items[:-1]) + (" and " if len(items) > 1 else "") + (items[-1] if items else "")

    def nonmult(o):
        return ", ".join(sorted({p["p"] for p in P if p["object"] == o and p["multiplier"] != FLAG}, key=int))

    out += [macro("exMultPop", fmt(len(pop))), macro("exMultTests", fmt(len(P))),
            macro("exMultFail", fmt(len(fails))),
            macro("exMultPopCoprime", fmt(sum(structure[o]["gcd_v_n"] == "1" for o in pop))),
            macro("exMultFailCoprime", fmt(len(fails_coprime))),
            macro("exMultFailCoprimeList", listing(fails_coprime)),
            macro("exFMTPop", fmt(len(fmt_pop))), macro("exFMTFail", fmt(len(fmt_fail))),
            macro("exFMTFailList", listing(fmt_fail)),
            macro("exMultTwoTests", fmt(len(two))), macro("exMultTwoFail", fmt(sum(p["multiplier"] != FLAG for p in two))),
            macro("exMultTwoSupport", fmt(sum(p["multiplier"] != FLAG and p["support_multiplier"] == FLAG for p in two))),
            macro("exMultOddTests", fmt(len(odd))), macro("exMultOddFail", fmt(sum(p["multiplier"] != FLAG for p in odd)))]
    # the multiplier fails, one row each (computed; Lean checks the sets of Examples fmt, smt, multconj)
    frows = [f"{structure[o]['v']} & {structure[o]['k']} & {structure[o]['lam']} & {group_tex(shape_of(structure[o]['group']))}"
             f" & {structure[o]['n']} & {structure[o]['gcd_v_n']} & {nonmult(o)}\\\\" for o in fails]
    (BUILD / "existence-nonmult.tex").write_text(r"""% generated by existence.py from data/existence/structure.tsv, prime_detail.tsv; do not edit
\begingroup\small
\begin{longtable}{@{}rrrlrrl@{}}
\caption{The stored sets with a prime $p\mid n$, $p\nmid v$, that is not a multiplier up to sign.}\label{tab:nonmult}\\
\toprule
$v$ & $k$ & $\lambda$ & Group & $n$ & $\gcd(v,n)$ & $p$\\
\midrule
\endfirsthead
\toprule
$v$ & $k$ & $\lambda$ & Group & $n$ & $\gcd(v,n)$ & $p$\\
\midrule
\endhead
""" + "\n".join(frows) + r"""
\bottomrule
\end{longtable}
\endgroup
""", encoding="utf-8", newline="\n")

    (BUILD / "existence.tex").write_text("% generated by existence.py; do not edit\n" + "".join(out),
                                         encoding="utf-8", newline="\n")
    print(f"sets {len(methods)}, triples {len(triples)}, credited {len(credited)} in {len(credits)} rows, "
          f"stored {len(S)}, multiplier fails {len(fails)}")


if __name__ == "__main__":
    main()
