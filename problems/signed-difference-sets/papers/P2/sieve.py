"""The census sieve (Section 10): each case we settle (among those open in version 2.0 of Gordon's table, numbers.split) is credited to the first method family, in section order (§3 → §7, then
the direct searches of App. C, then §8), that settles it, counting both the family of its Lean proof and every family whose complete reach scan
(data/reach-scan/matrix) kills it. Exists cases go to §8. Writes data/sieve.tsv (one row per case) and build/sieve.tex
(macros, the waterfall table, the flow). latexmk runs it after numbers.py; its totals are checked against build/numbers.tex.
The counts are computed: a scan kill is not a Lean proof; each case's Lean theorem is the one in instances.csv."""
import csv
import importlib.util
import io
import math
import re
import subprocess
from dataclasses import dataclass
from enum import IntEnum
from pathlib import Path

HERE = Path(__file__).parent
_spec = importlib.util.spec_from_file_location("p2_numbers", HERE / "numbers.py")  # not `numbers`: a stdlib module
nb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(nb)
_spec = importlib.util.spec_from_file_location("reach_analyze", HERE / "data" / "reach-scan" / "analyze.py")
scan = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(scan)

SIEVE_TSV = HERE / "data" / "sieve.tsv"
OPEN_TSV = HERE / "data" / "census" / "open.tsv"  # the cases open after the flow (id, key): the open-case scripts read it
SCAN_TABLE = "9c13ce0e31028131a6d3ccd2615980655ab17a34"  # instances.csv as the reach scan (2026-11-27) read it
REACH_TSV = "papers/P2/data/reach.tsv"  # Table 13's tests (relative to the problem folder), read as at the baseline
# The new results of Section 1.3 (F13 of the final review): the three criteria with a test in Table 13; the other two
# are a weighing matrix outside the table and a construction, with no test
NEW_RESULTS_TESTED = ("thm:sylow", "thm:cube", "thm:unram")
NEW_RESULTS_UNTESTED = ("thm:cw195", "thm:rdsminus")
NEW_RESULTS_EXCLUSIVE = 96  # R160 O1, the author's count: cases settled here that only the new results exclude
KEY_RE = re.compile(r"SDS\((-?\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")  # (v,k,lambda,[invariants of G])
LEAN_PREFIX = "SignedDifferenceSets."
ROW_MODULE_SUFFIX = re.compile(r"\d*_not_hasSDS$")  # SignedDifferenceSets.sylowRows3_not_hasSDS -> sylowRows


class Family(IntEnum):
    """The method families; the value is the sieve order (section order, the searches of App. C before §8)."""
    COUNTING = 1
    CHARACTERS = 2
    PRIME_ONCE = 3
    DESCENT = 4
    LINES = 5
    SEARCH = 6
    CONSTRUCTIONS = 7


FAMILY_SECTION = {  # where the family sits in the paper; data/sieve.tsv's family columns
    Family.COUNTING: "3", Family.CHARACTERS: "4", Family.PRIME_ONCE: "5", Family.DESCENT: "6", Family.LINES: "7",
    Family.SEARCH: "C", Family.CONSTRUCTIONS: "8",
}
FAMILY_HEAD = {f: rf"\S{sec}" for f, sec in FAMILY_SECTION.items() if sec.isdigit()} | {Family.SEARCH: "App.~C"}
FAMILY_TITLE = {
    Family.COUNTING: "Counting conditions",
    Family.CHARACTERS: "Self-conjugacy and character values",
    Family.PRIME_ONCE: "Primes dividing $n$ exactly once",
    Family.DESCENT: "Field descent and multipliers",
    Family.LINES: "Several quotients and twisted contractions",
    Family.SEARCH: "Direct search",
    Family.CONSTRUCTIONS: "Constructions",
}
FAMILY_MACRO = {  # macro stem per family (letters only)
    Family.COUNTING: "Counting", Family.CHARACTERS: "Characters", Family.PRIME_ONCE: "PrimeOnce",
    Family.DESCENT: "Descent", Family.LINES: "Lines", Family.SEARCH: "Search",
    Family.CONSTRUCTIONS: "Constructions",
}


class Basis:
    """Why a case is credited to its family."""
    BOTH = "both"  # its Lean proof is in the family and a scan of the family kills it
    SCAN = "scan"  # a scan of an earlier family than its Lean proof's kills it
    LEAN = "lean"  # only its Lean proof is in the family (no scan of the family kills it)
    SET = "set"  # an exists case: its set, checked in Lean (§8)


@dataclass(frozen=True)
class Criterion:
    key: str
    label: str  # the paper's label, or the claim ID where the paper has none yet
    family: Family


# In section order, and within a family in the order of frame.md's section contents: a scan-credited case takes the
# first criterion of its family that kills it.
CRITERIA = [Criterion(*c) for c in [
    ("parity", "thm:parity", Family.COUNTING),
    ("complement", "thm:complement", Family.COUNTING),
    ("onezero", "res:onezero", Family.COUNTING),  # k = v - 1 (C107; Z120)
    ("planar", "thm:planar", Family.COUNTING),
    ("fullweight", "cor:fullweight", Family.COUNTING),
    ("twotorsion", "thm:twotorsion", Family.COUNTING),
    ("turyn", "thm:turyn", Family.CHARACTERS),  # C5 or C13
    ("composite", "C23", Family.CHARACTERS),
    ("box", "prop:box", Family.CHARACTERS),
    ("selfconjvalue", "thm:selfconjvalue", Family.CHARACTERS),
    ("descent", "thm:descent", Family.CHARACTERS),
    ("rigid", "thm:rigid", Family.CHARACTERS),
    ("ma", "thm:ma", Family.CHARACTERS),
    ("maedge", "C33", Family.CHARACTERS),
    ("macomb", "cor:macomb", Family.CHARACTERS),
    ("halving", "thm:halving", Family.CHARACTERS),  # the halved row (C26), as scanned
    ("halvingother", "thm:halving", Family.CHARACTERS),  # halving with a pair or orbit search, below a cyclic 2-part
    ("mod8", "cor:mod8", Family.CHARACTERS),
    ("divided", "prop:divided", Family.CHARACTERS),  # one or two levels, residue class (C34, C36, C38)
    ("dividedcounts", "prop:divided", Family.CHARACTERS),  # value counts (C39), as scanned
    ("even", "prop:divided", Family.CHARACTERS),  # the even contraction (C28)
    ("smallexp2", "thm:smallexp", Family.CHARACTERS),
    ("smallexp4", "thm:smallexp", Family.CHARACTERS),
    ("smallexp3", "thm:smallexp", Family.CHARACTERS),
    ("sylow", "thm:sylow", Family.CHARACTERS),
    ("cube", "thm:cube", Family.CHARACTERS),
    ("marked", "prop:marked", Family.CHARACTERS),
    ("defect", "thm:defect", Family.CHARACTERS),
    ("block", "thm:block", Family.CHARACTERS),
    ("rulee", "thm:rulee", Family.CHARACTERS),
    ("edge", "thm:edge", Family.CHARACTERS),
    ("sc2", "prop:sc2", Family.CHARACTERS),
    ("matower", "rem:matower", Family.CHARACTERS),
    ("epattern", "thm:epattern", Family.CHARACTERS),  # C113, the E-only end
    ("modqsplit", "prop:modqsplit", Family.PRIME_ONCE),
    ("wilbrink", "thm:wilbrink", Family.PRIME_ONCE),
    ("ruleP", "cor:ruleP", Family.PRIME_ONCE),
    ("ruleW", "cor:ruleW", Family.PRIME_ONCE),
    ("ruleR", "thm:ruleR", Family.PRIME_ONCE),
    ("fboundstep", "thm:fbound", Family.DESCENT),  # one step (C32)
    ("fboundchain", "thm:fbound", Family.DESCENT),  # chains (C35)
    ("unram", "thm:unram", Family.DESCENT),
    ("kronecker", "thm:kronecker", Family.DESCENT),
    ("inertia", "thm:inertia", Family.DESCENT),
    ("baumert", "app:searches", Family.DESCENT),  # Baumert's method (C52): §6's family, described with the searches of App. C
    ("mcfarland", "thm:mcfarland", Family.DESCENT),  # with the orbit exhaustion
    ("contracted", "C10", Family.DESCENT),  # the contracted multiplier theorem, with the coset search
    ("exempt", "thm:exempt", Family.DESCENT),
    ("partial", "thm:partial", Family.DESCENT),
    ("defectmult", "thm:defectmult", Family.DESCENT),
    ("ramified", "thm:ramified", Family.DESCENT),
    ("johnsonA", "thm:johnsonA", Family.DESCENT),  # C116, with the orbit exhaustion
    ("ruleqplain", "prop:ruleq", Family.DESCENT),  # the plain bound L0, as scanned
    ("ruleq", "prop:ruleq", Family.DESCENT),  # signed, relaxed, bitset, Q2 forms
    ("forcedzeros", "C104", Family.DESCENT),  # C104 and C105 (frame: §6 beside rule Q)
    ("splitsearch", "C106", Family.DESCENT),  # the split at an involution, with McFarland's multipliers
    ("confinement", "thm:confinement", Family.DESCENT),
    ("intchannel", "thm:intchannel", Family.DESCENT),
    ("fibreres", "prop:fibreres", Family.DESCENT),
    ("crosslink", "prop:crosslink", Family.DESCENT),
    ("orbitfibres", "prop:orbitfibres", Family.DESCENT),
    ("periodpair", "thm:periodpair", Family.DESCENT),
    ("ils", "thm:ils", Family.LINES),  # Z_p^2 quotients, hyperplanes (C40, C41, C43)
    ("klein", "prop:klein", Family.LINES),  # tomography modulo 4 on Z_2^2 x Z_3 (C42)
    ("tomosq", "thm:tomosq", Family.LINES),
    ("twist", "ex:twist", Family.LINES),  # the Z2-twist (C45)
    ("lineblocks", "thm:lineblocks", Family.LINES),
    ("z3z3", "thm:z3z3", Family.LINES),
    ("ownership", "prop:ownership", Family.LINES),
    ("ruleD", "prop:ruleD", Family.LINES),
    ("tan", "thm:tan", Family.LINES),
    ("signedam", "thm:signedam", Family.LINES),
    ("dichotomy", "thm:dichotomy", Family.LINES),
    ("ruleT", "prop:ruleT", Family.LINES),
    ("join2", "prop:join2", Family.LINES),
    ("join4", "prop:join4", Family.LINES),
    ("join8", "prop:join8", Family.LINES),
    ("halvedjoin", "prop:halvedjoin", Family.LINES),
    ("oddfibre", "prop:oddfibre", Family.LINES),
    ("twoadic", "prop:twoadic", Family.LINES),
    ("spike", "prop:spike", Family.LINES),
    ("exhaustive", "C2", Family.SEARCH),  # the whole group
    ("contraction", "C3", Family.SEARCH),  # contraction to a quotient, then a search
    ("lift", "app:searches", Family.SEARCH),  # contraction, then a lift coset by coset (C103)
    ("pds", "thm:pds", Family.CONSTRUCTIONS),
    ("rdsminus", "thm:rdsminus", Family.CONSTRUCTIONS),
    ("rdscomb", "thm:rdscomb", Family.CONSTRUCTIONS),
    ("sets", "sec:family8", Family.CONSTRUCTIONS),  # the sets found: searches, cyclotomy, transfers, rounds
]]
BY_KEY = {c.key: c for c in CRITERIA}
ORDER = {c.key: i for i, c in enumerate(CRITERIA)}

# The complete reach scans (as data/curate_reach.py; partial scans do not count): analyze.py's criterion -> criterion key
SCANS = {
    "Support parity": "parity",
    "Complement positivity": "complement",
    "H2 on 2-rank >= 4": "twotorsion",
    "Planar zeros": "planar",
    "C5 or C13 (their shared module)": "turyn",
    "Box bound": "box",
    "Several self-conjugate primes (CRT)": "composite",
    "Marked counts, LP form": "marked",
    "Real characters on C2^r": "smallexp2",
    "Gaussian characters": "smallexp4",
    "Eisenstein characters": "smallexp3",
    "Sylow divisibility (odd p; p = 2)": "sylow",
    "Ma's lemma": "ma",
    "Ma with extra self-conjugate modulus": "macomb",
    "Ma at its edge": "maedge",
    "Halving at Ma's edge, descent form": "mod8",
    "C26 via the halved row (halved row by C21/C26/C7)": "halving",
    "Value counts of the divided vector": "dividedcounts",
    "Coset-type counts on a Ma quotient": "defect",
    "Rule E": "rulee",
    "Field descent without ramification": "unram",
    "Schmidt field descent, one step": "fboundstep",
    "Schmidt field descent, chains": "fboundchain",
    "Inertia rule": "inertia",
    "Confinement (incl. p = 2 form)": "confinement",
    "Integer channels": "intchannel",
    "Tomography at n = p^2": "tomosq",
    "Line blocks S8": "lineblocks",
    "Z3 x Z3 coset counts S8'": "z3z3",
    "Rule Q, plain bound L0": "ruleqplain",
    "Wilbrink at 2": "wilbrink",
    "Slice lemma, rule P": "ruleP",
    "Cube rule": "cube",
    "SC2 (2-groups, n = 4^e)": "sc2",
}

# The criterion of each Solution's Lean proof (solutions.md, claims/); a dict splits a Solution by its Lean row module.
LEAN = {
    "Z1": "exhaustive", "Z2": "contraction", "Z26": "contraction", "Z41": "contraction", "Z33": "lift",
    "Z11": "parity", "Z120": "onezero", "Z97": "planar", "Z67": "fullweight", "Z104": "splitsearch",
    "Z47": {"ComplementRows": "complement", "TwoTorsionRows": "twotorsion"},
    "Z8": "turyn", "Z9": "turyn", "Z22": "composite", "Z10": "box", "Z62": "selfconjvalue", "Z61": "descent",
    "Z60": "rigid", "Z105": "rigid", "Z118": "rigid", "Z24": "ma", "Z35": "maedge", "Z48": "macomb",
    "Z29": {"HalfRows": "halving", "descentRows": "mod8"}, "Z37": "halvingother", "Z40": "halvingother",
    "Z69": "halvingother", "Z32": "even", "Z39": "divided", "Z42": "divided",
    "Z43": {"MaCountRows": "dividedcounts", "MaDividedResRows": "divided"}, "Z63": "divided",
    "Z17": "smallexp2", "Z18": "smallexp4", "Z19": "smallexp3", "Z25": "sylow", "Z74": "cube",
    "Z16": "marked", "Z38": "marked", "Z46": "defect", "Z65": "block", "Z68": "rulee", "Z66": "edge", "Z73": "sc2",
    "Z64": "matower", "Z112": "epattern",
    "Z79": "modqsplit", "Z80": "modqsplit", "Z81": "modqsplit", "Z106": "modqsplit", "Z117": "modqsplit", "Z82": "wilbrink",
    "Z92": {"G3Rows": "ruleP", "G3WRows": "ruleW", "G3RRows": "ruleR"},
    "Z36": {"fieldDescentRows": "fboundstep", "fieldDescentChainRows": "fboundchain"}, "Z30": "unram",
    "Z75": "kronecker", "Z77": "inertia", "Z76": "baumert", "Z15": "mcfarland", "Z27": "mcfarland", "Z108": "mcfarland",
    "Z28": "contracted", "Z51": "contracted", "Z113": "contracted", "Z115": "johnsonA", "Z31": "exempt", "Z52": "partial", "Z54": "defectmult", "Z53": "ramified",
    "Z57": {"RuleQRows": "ruleqplain", "RuleQRamRows": "ruleqplain", "RuleQSignRows": "ruleq", "RuleQSignNarrowRows": "ruleq",
            "RuleQSignBitsRows": "ruleq", "RuleQRelaxRows": "ruleq", "RuleQ2Rows": "ruleq"},
    "Z102": "forcedzeros", "Z103": "forcedzeros",
    "Z78": {"ConfinementRows": "confinement", "IntegerChannelRows": "intchannel"}, "Z59": "fibreres",
    "Z55": "crosslink", "Z56": "orbitfibres", "Z58": "periodpair",
    "Z44": {"KleinTomographyRows": "klein", "TomographyRows": "ils", "TomographyQuotRows": "ils",
            "TomographyFlatRows": "ils"}, "Z90": "ils", "Z109": "ils", "Z119": "ils", "Z45": {"TomographySquareRows": "tomosq", "TwistSelfConjRows": "twist"},
    "Z83": "lineblocks", "Z84": "z3z3", "Z85": "ownership", "Z86": "ruleD", "Z91": "tan", "Z98": "tan",
    "Z94": "signedam", "Z93": "dichotomy", "Z87": "ruleT", "Z99": "join2", "Z88": "join4", "Z107": "join4", "Z114": "join4",
    "Z95": "join8", "Z116": "join8", "Z121": "join8", "Z70": "halvedjoin", "Z71": "oddfibre", "Z89": "twoadic", "Z72": "spike",
    "Z14": "pds", "Z111": "pds", "Z21": "rdsminus", "Z23": "rdscomb",
    **{z: "sets" for z in ["Z3", "Z4", "Z5", "Z6", "Z7", "Z12", "Z13", "Z20", "Z34", "Z49", "Z50", "Z96", "Z101", "Z110"]},
}

COLUMNS = ["id", "key", "status", "family", "criterion", "label", "basis", "lean_family", "lean_criterion",
           "scan_families", "scan_criteria", "reach_families", "scanned", "solution", "lean"]


def row_module(lean: str) -> str:
    """The Lean row module: the second component of the name, or the stem of a one-component row theorem."""
    parts = lean.removeprefix(LEAN_PREFIX).split(".")
    return parts[0] if len(parts) >= 2 else ROW_MODULE_SUFFIX.sub("", parts[0])


def lean_criterion(r: dict) -> Criterion:
    entry = LEAN[r["solution"]]
    return BY_KEY[entry[row_module(r["lean"])] if isinstance(entry, dict) else entry]


def scan_kills() -> dict[str, set[str]]:
    """Row id -> the criterion keys whose complete scan kills it."""
    rules = {name: rfiles for name, _, _, rfiles, _, _ in scan.CRITERIA}
    kills: dict[str, set[str]] = {}
    for name, key in SCANS.items():
        data = [scan.load(f) for f in rules[name]]
        assert all(d is not None and d["done"] for d in data), name
        for rid in set().union(*[d["kills"] for d in data]):
            kills.setdefault(rid, set()).add(key)
    return kills


def scan_universe() -> set[str]:
    """The rows the scan ran on: `none` and `exists` rows of instances.csv at SCAN_TABLE (it fired on no `exists` row)."""
    text = subprocess.run(["git", "show", f"{SCAN_TABLE}:./instances.csv"], cwd=nb.PROBLEM, check=True,
                          capture_output=True, encoding="utf-8").stdout
    return {r["id"] for r in csv.DictReader(io.StringIO(text)) if r["status"] in (nb.NONE, nb.EXISTS)}


def prime_powers(x: int) -> dict[int, int]:
    """The factorization of x > 0: prime -> exponent."""
    f, d = {}, 2
    while d * d <= x:
        while x % d == 0:
            f[d] = f.get(d, 0) + 1
            x //= d
        d += 1
    if x > 1:
        f[x] = f.get(x, 0) + 1
    return f


def parameters(key: str) -> tuple[int, int, int, int]:
    """v, k, lambda and exp G of a case key."""
    v, k, lam, inv = KEY_RE.fullmatch(key).groups()
    return int(v), int(k), int(lam), math.lcm(*map(int, inv.split(",")))


def he_wu_excludes(key: str) -> bool:
    """He and Wu's Theorem 3.2: a prime p to an odd power in n with p^j = -1 modulo a divisor m > 1 of exp G prime to p."""
    v, k, lam, e = parameters(key)
    def selfconj(p: int, m: int) -> bool:
        return math.gcd(p, m) == 1 and any(pow(p, j, m) == m - 1 for j in range(1, m + 1))
    return any(a % 2 and any(e % m == 0 and selfconj(p, m) for m in range(2, e + 1))
               for p, a in prime_powers(k - lam).items())


def turyn_sylow_excludes(key: str) -> bool:
    """The classical part of Theorem 4.21 (Turyn's lemma at a quotient of order p^t, p^t || v): p^min(t, e/2) | s for
    p odd with p^e || n (e even), and for p = 2 that n = m^2 is a square and 2^min(t, w) | s with 2^w || m."""
    v, k, lam, _ = parameters(key)
    n, s = k - lam, math.isqrt(k + lam * (v - 1))
    assert s * s == k + lam * (v - 1), key
    for p, t in prime_powers(v).items():
        e = prime_powers(n).get(p, 0)
        if p == 2:
            m = math.isqrt(n)
            if m * m != n or s % 2 ** min(t, e // 2):
                return True
        elif s % p ** min(t, e // 2):
            return True
    return False


def sieve(r: dict, kills: set[str]) -> dict:
    lean = lean_criterion(r)
    scanned = sorted((BY_KEY[k] for k in kills), key=lambda c: ORDER[c.key])
    if r["status"] == nb.EXISTS:
        assert lean.family == Family.CONSTRUCTIONS and not scanned, r["id"]
    else:
        assert lean.family != Family.CONSTRUCTIONS, r["id"]
    family = min([lean.family] + [c.family for c in scanned])
    in_family = [c for c in scanned if c.family == family]
    if r["status"] == nb.EXISTS:
        credited, basis = lean, Basis.SET
    elif lean.family == family:
        credited, basis = lean, (Basis.BOTH if in_family else Basis.LEAN)
    else:
        credited, basis = in_family[0], Basis.SCAN
    scan_families = sorted({c.family for c in scanned})
    return dict(family=family, criterion=credited.key, label=credited.label, basis=basis, lean_family=lean.family,
                lean_criterion=lean.key, scan_families=scan_families, scan_criteria=[c.key for c in scanned],
                reach_families=sorted(set(scan_families) | {lean.family}))


def tsv_line(r: dict, s: dict, scanned: bool) -> str:
    nums = lambda fs: ",".join(FAMILY_SECTION[f] for f in fs)  # noqa: E731
    cells = [r["id"], r["key"], r["status"], FAMILY_SECTION[s["family"]], s["criterion"], s["label"], s["basis"],
             FAMILY_SECTION[s["lean_family"]], s["lean_criterion"], nums(s["scan_families"]), ",".join(s["scan_criteria"]),
             nums(s["reach_families"]), "yes" if scanned else "no", r["solution"], r["lean"]]
    return "\t".join(cells)


def waterfall(start: int, settled: dict[Family, int], elsewhere: int) -> str:
    lines = [r"\begin{tabular}{@{}lrr@{}}", r"\toprule", r"Family & Settled here & Remaining after \\", r"\midrule",
             rf"Open in version 2.0 & & {nb.fmt(start)} \\"]
    left = start
    for f in Family:
        left -= settled[f]
        lines.append(rf"{FAMILY_HEAD[f]} {FAMILY_TITLE[f]} & {nb.fmt(settled[f])} & {nb.fmt(left)} \\")
    lines += [r"\midrule", rf"Ours in all & {nb.fmt(sum(settled.values()))} & {nb.fmt(left)} \\",
              rf"Decided elsewhere & {nb.fmt(elsewhere)} & {nb.fmt(left - elsewhere)} \\", r"\bottomrule",
              r"\end{tabular}"]
    return "\n".join(lines)


def main() -> None:
    rows = list(csv.DictReader(io.StringIO(nb.baseline_text("instances.csv"))))
    split = nb.split(rows)
    ours = sorted(split.ours, key=lambda r: int(r["id"][1:]))  # numbers.py's ourRows
    assert set(LEAN) >= {r["solution"] for r in ours}, {r["solution"] for r in ours} - set(LEAN)
    kills, universe = scan_kills(), scan_universe()
    sieved = {r["id"]: sieve(r, kills.get(r["id"], set())) for r in ours}
    assert len(sieved) == len(ours)  # every case credited exactly once

    settled = {f: sum(s["family"] == f for s in sieved.values()) for f in Family}
    by_basis = {b: sum(s["basis"] == b for s in sieved.values()) for b in (Basis.BOTH, Basis.SCAN, Basis.LEAN, Basis.SET)}
    # Lean-only credits whose criterion has no scan test (as against a scan that misses the case)
    scan_keys = set(SCANS.values())
    lean_untested = sum(s["basis"] == Basis.LEAN and s["criterion"] not in scan_keys for s in sieved.values())
    paper = (nb.BUILD / "numbers.tex").read_text(encoding="utf-8")
    number = lambda name: int(re.search(r"\\newcommand\{\\" + name + r"\}\{([\d{},]+)\}$", paper, re.M)  # noqa: E731
                               .group(1).replace("{,}", ""))
    start, elsewhere = number("openAfterHeWu"), number("correctionsOpen") + number("johnsonCertified")  # v2.0's open cases
    assert sum(settled.values()) == len(ours) == number("ourRows")
    assert settled[Family.CONSTRUCTIONS] == by_basis[Basis.SET] == number("ourExists")
    assert by_basis[Basis.BOTH] + by_basis[Basis.SCAN] + by_basis[Basis.LEAN] == number("ourNone")
    assert start - len(ours) - elsewhere == number("stillOpen")

    still_open = split.still_open
    assert len(still_open) == number("stillOpen")
    OPEN_TSV.write_text("\n".join(["id\tkey"] + [f"{r['id']}\t{r['key']}" for r in still_open]) + "\n",
                        encoding="utf-8", newline="\n")
    SIEVE_TSV.write_text("\n".join(["\t".join(COLUMNS)] + [tsv_line(r, sieved[r["id"]], r["id"] in universe)
                                                           for r in ours]) + "\n", encoding="utf-8", newline="\n")
    out, left = [], start
    for f in Family:
        left -= settled[f]
        out += [nb.macro(f"sieve{FAMILY_MACRO[f]}", nb.fmt(settled[f])),
                nb.macro(f"sieveLeft{FAMILY_MACRO[f]}", nb.fmt(left))]
    out += [nb.macro("sieveElsewhere", nb.fmt(elsewhere)),
            nb.macro("sieveByScan", nb.fmt(by_basis[Basis.BOTH] + by_basis[Basis.SCAN])),
            nb.macro("sieveScanEarlier", nb.fmt(by_basis[Basis.SCAN])),
            nb.macro("sieveLeanOnly", nb.fmt(by_basis[Basis.LEAN])),  # none cases; the exists cases are \sieveConstructions
            nb.macro("sieveLeanUntested", nb.fmt(lean_untested)),
            nb.macro("sieveFlow", r" $\to$ ".join(
                [nb.fmt(start)] + [nb.fmt(start - sum(settled[g] for g in Family if g <= f)) for f in Family]
                + [nb.fmt(start - len(ours) - elsewhere)])),
            nb.macro("sieveTable", waterfall(start, settled, elsewhere))]
    # the cases settled here that only the new results of Section 1.3 exclude (R160 O1): killed by a new result's test
    # and by no other test of Table 13 ("Excluded by no other"), and excluded neither by He and Wu's Theorem 3.2 nor by
    # the classical part of Theorem 4.21 (Turyn's lemma), which have no test there
    reach = list(csv.DictReader(io.StringIO(nb.baseline_text(REACH_TSV)), delimiter="\t"))
    tested = [r for r in reach if r["label"] in NEW_RESULTS_TESTED]
    assert sorted(r["label"] for r in tested) == sorted(NEW_RESULTS_TESTED), "one test per new criterion"
    assert not [r for r in reach if r["label"] in NEW_RESULTS_UNTESTED]
    new_keys = {c.key for c in CRITERIA if c.label in NEW_RESULTS_TESTED}
    only_new = {rid for rid, ks in kills.items() if len(ks) == 1 and ks <= new_keys}
    assert len(only_new) == sum(int(r["unique"]) for r in tested), "Table 13's column Excluded by no other"
    exclusive = [r for r in ours if r["id"] in only_new
                 and not he_wu_excludes(r["key"]) and not turyn_sylow_excludes(r["key"])]
    assert len(exclusive) == NEW_RESULTS_EXCLUSIVE, len(exclusive)
    out.append(nb.macro("newResultsExclusive", nb.fmt(len(exclusive))))
    nb.BUILD.mkdir(exist_ok=True)
    (nb.BUILD / "sieve.tex").write_text("".join(out), encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
