"""Writes the criteria tables. latexmk runs it after sieve.py.

build/reach.tex (Table tab:reach, Appendix D: every family's criteria, main text then Appendix B, the direct searches and
the constructions, with the cases the sieve credits to each row, read from data/sieve.tsv) and build/families.tex (Table
tab:families, the introduction's results by family; its "cases settled" are the sieve's macros from build/sieve.tex).
Old draft, until the introduction is rewritten (C11): build/known.tex (tab:known). The old single overview table
(overview()) is no longer written (C6), nor are the per-section reach tables (C8, decision D2).

Counts come from instances.csv and data/reach.tsv at the baseline tag (numbers.py); a reach test is matched by its name, its
reference read from the working data/reach.tsv. Lean names are those appendix.py lists for the statement, each checked to be
declared; an Example's case is read from its environment in the sections and checked against the baseline table.
Rows keep the order of frame.md's section contents; every reach test and every settled case sits in exactly one row.
"""
import csv
import importlib.util
import io
import re
from dataclasses import dataclass
from pathlib import Path

import appendix

HERE = Path(__file__).parent
_spec = importlib.util.spec_from_file_location("p2_numbers", HERE / "numbers.py")  # `numbers` is a stdlib module
nums = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(nums)

REACH = "papers/P2/data/reach.tsv"  # relative to the problem folder, as at the baseline
REF = {"thm": "Thm.", "prop": "Prop.", "cor": "Cor.", "lem": "Lemma", "rem": "Rem.", "ex": "Ex.", "res": "Result", "sec": r"\S", "app": "App."}
RESULTS = {"lem:square", "lem:translate", "lem:contraction", "thm:pds",  # printed in the Result environment (Section 2)
           "thm:turyn", "thm:selfconjvalue", "thm:descent", "thm:ma", "cor:macomb",  # Section 4
           "thm:modq", "thm:wilbrink",  # Section 5
           "thm:fbound", "thm:kronecker", "thm:mcfarland", "thm:contracted", "thm:exempt", "thm:partial",  # Section 6
           "thm:ils", "thm:tan"}  # Section 7
TIMEOUTS = "timeouts"
# the runs of the tests on the cases with a set (App. C.1's claim): experiments E27, E28, relative to the problem folder
SET_RUNS = ("experiments/E28/gaps.tsv", "experiments/E28/z110.tsv", "experiments/E27/validate.tsv")
NO_VERDICT, KILL = {"TIMEOUT", "ERR", "RAM"}, "K"
OVERVIEW, KNOWN_COLS = "pprrrpp", "pppp"  # column kinds of the two tables
NOT_IN_LEAN = "not in Lean"
SOLUTION = re.compile(r"Z\d+")
KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")
EXAMPLE_CASE = re.compile(r"parameters \$\((\d+),(-?\d+),(-?\d+)\)\$\s+in\s+\$([^$]*)\$")
GROUP_FACTOR = re.compile(r"\\mathbb\{Z\}_\{?(\d+)\}?(?:\^\{?(\d+)\}?)?")
LABEL = re.compile(r"\\label\{([^}]*)\}")
LEAN_TEXT = ("preliminaries", "counting", "characters", "primeonce", "fielddescent", "multipliers", "lines", "constructions", "technical", "searches", "tables")  # sections whose text may name a Lean name (lean_ok)
LABEL_TEXT = ("preliminaries", "counting", "characters", "primeonce", "fielddescent", "multipliers", "lines", "technical", "constructions", "census", "searches", "tables")  # sections whose labels a row may cite


@dataclass(frozen=True)
class Test:
    """A test of data/reach.tsv, by its name there; `sub` labels it on a row of its own under its criterion."""
    name: str
    sub: str | None = None


@dataclass(frozen=True)
class Criterion:
    name: str
    label: str
    hypothesis: str
    settles: tuple[str, ...]  # the Solutions (Z<n>) or Lean row modules whose rows the section counts for it
    lean: tuple[str, ...]  # names appendix.py lists for `label`
    example: str | None = None  # label of its Example in results.tex
    tests: tuple[Test, ...] = ()
    where: str | None = None  # a regex the row key must match (splits one Solution between two criteria)
    lean_label: str | None = None  # the statement appendix.py now lists the Lean names under, if not `label`
    claims: tuple[str, ...] = ()  # claims whose Lean names it may use (a statement not yet in the paper)


@dataclass(frozen=True)
class Known:
    name: str
    label: str | None  # its statement or remark in Section 2; None for a result stated in the text only
    statement: str
    cites: tuple[str, ...]
    lean: tuple[str, ...]  # () when not in Lean
    claims: tuple[str, ...] = ()  # claims whose Lean names it may use besides its statement's (text without a label)
    indent: bool = False  # a form of the result above it


CRITERIA = (
    Criterion("Support parity", "thm:parity", r"$v$ odd, $\lambda$ even; the zero count $d = v-k$",
              ("ParityRows",), ("IsSDS.exists_zeros_of_parity",), "ex:parity", (Test("Support parity"),)),
    Criterion("Planar zero sets", "thm:planar",
              r"$v$ odd, $\lambda$ even, $d(d-1) = v-1$; $x\mapsto 2^jx$ of order $3$ without fixed points",
              ("PlanarZerosRows",), ("IsSDS.false_of_planarZeros",), None, (Test("Planar zero sets"),)),
    Criterion("Complement bounds", "thm:complement", r"$s$ large: minus points counted on $1-D\ge0$",
              ("ComplementRows",), ("General.complement_bounds",), "ex:complement", (Test("Complement positivity"),)),
    Criterion("Full weight", "cor:fullweight", r"$k = v-1$, $v$ odd, $\lambda\equiv v-2\pmod 4$",
              ("FullWeightRows",), ("not_hasSDS_of_d2",)),
    Criterion("Large primes", "cor:ruleP", r"$v = pw$, $p\nmid w$, $p\,\|\,n$, $3\le w\le p-2$",
              ("G3Rows",), ("Slice.not_hasSDS_of_large_prime",), "ex:ruleP", (Test("Rule P"),)),
    Criterion("Slice weights", "cor:ruleW", r"$p\,\|\,n$, $p\,\|\,v$: slice weights; a search",
              ("G3WRows",), ("General.slice_weights",)),
    Criterion(r"Multipliers for $p\,\|\,n$", "thm:ruleR", r"$p\,\|\,n$, $p\,\|\,v$: a multiplier at $p$; a search",
              ("G3RRows",), ("General.ruleR_multiplier",), "ex:ruleR"),
    Criterion("Sylow divisibility", "thm:sylow", r"a quotient of order $p^t$, $p^e\mid n$",
              ("Z25",), ("General.sylow_odd_quot",), "ex:sylow", (Test("Sylow divisibility"),)),
    Criterion("Cube rule", "thm:cube",
              r"$n = pm^2$, $p\equiv1$, primes of $m\equiv2\pmod3$; a quotient $\mathbb{Z}_3^r$",
              ("Z74",), ("General.cube_rule",), "ex:cube", (Test("Cube rule"),)),
    Criterion("Characters of small exponent", "thm:smallexp", r"a quotient of exponent $2$, $4$ or $3$",
              ("Z17", "Z18", "Z19"), ("not_hasSDS_of_realChars", "not_hasSDS_of_gaussChars", "not_hasSDS_of_eisensteinChars"),
              None, (Test("Characters of exponent $2$", "exponent $2$"), Test("Characters of exponent $4$", "exponent $4$"),
                     Test("Characters of exponent $3$", "exponent $3$"))),
    Criterion("Unramified descent", "thm:unram", r"a quotient $\mathbb{Z}_u$, $\gcd(u,n) = 1$, multipliers $1+Fj$",
              ("Z30",), ("IsSDS.totient_mul_le",), None, (Test("Unramified field descent"),)),
    Criterion("Inertia", "thm:inertia", r"$n = p$; a quotient $\mathbb{Z}_{pr}$, $p\neq r$ odd primes",
              ("Z77",), ("General.no_autocorr_inertia",), "ex:inertia", (Test("Inertia rule"),)),
    Criterion("Confinement", "thm:confinement", r"$p^2\mid u$; a translate fixed modulo $P$, checked by levels",
              ("ConfinementRows",), ("Confinement.mul_le_of_confined",), None, (Test("Confinement"),)),
    Criterion("Interval bound", "prop:box", r"Turyn's congruence modulo $p^j$ with $|a|\le c$",
              ("BoxRows",), ("not_hasSDS_of_box",), None, (Test("Box bound"),)),
    Criterion("Ma with self-conjugate moduli", "cor:macomb", r"Ma's setting and self-conjugate $q_i$ with $q_i^{2j_i}\mid n$",
              ("Z48",), ("maCombRule",), None, (Test("Ma's lemma with a second modulus"),)),
    Criterion("Rigid images", "thm:rigid", r"$n = q^2$, primes of $q$ self-conjugate; a search on a lift",
              ("RigidRows",), ("Rigid.eq_rigid",)),
    Criterion("Halving", "thm:halving", r"an involution $h$ with $D(x+h)\equiv D(x)\pmod 2$",
              ("Z29", "Z37", "Z40", "Z69", "Z32"), ("hasSDS_half_of_parity",), "ex:halving",
              (Test("Halving, parity form", "parity form"), Test("Halving, the halved row", "the halved row"))),
    Criterion("Divided contraction", "prop:divided", r"Ma's setting with $b\ge1$: coset sums divided by $p$",
              ("Z39", "Z42", "Z43", "Z63"), ("General.ma_exists_divided",), None,
              (Test("Divided contraction, value counts", "value counts"),)),
    Criterion("Block structure", "thm:block", r"$n = p^{2a}$, $p$ self-conjugate modulo $\exp(G/U)$",
              ("FibreRows", "FibreQuotRows"), ("FibreBlock.IsSDS.block_cls",)),
    Criterion("Multiplier theorem with a size condition", "thm:defectmult", r"a part $n_1>v-2s+\lambda$ of $n$, $\gcd(v,n_1) = 1$",
              ("Z54",), ("IsSDS.exists_fixed_of_defect",)),
    Criterion("Ramified multipliers", "thm:ramified", r"$q\,\|\,v$, $q^E\,\|\,n$, $q^{E-1}>v-2s+\lambda$",
              ("Z53",), ("RM.pow_dvd_cross_ram",)),
    Criterion("Forced cosets", "prop:ruleq", r"multipliers fixing $D$; forced cosets of an element of odd order",
              ("Z57",), ("RuleQ.mul_le_unforced",), None, (Test("Rule Q, the bound", "the bound alone"),)),
    Criterion("Line-sum test", "thm:ils", r"a quotient $\mathbb{Z}_p^2$: one vector per line; a search",
              ("Z44", "Z90"), ("TomographyFlat.sum_contract_flat",)),
    Criterion("Line sums at $n = p^2$", "thm:tomosq", r"a quotient $\mathbb{Z}_p^2$, $n = p^2$, $cp<q+p-1$, $p\nmid q+1$",
              ("TomographySquareRows",), ("Tomography.not_hasSDS_sq",), "ex:tomosq", (Test("Tomography at $n = p^2$"),)),
    Criterion("Tan's twisted contractions", "thm:tan", r"a quotient $\mathbb{Z}_{p^{b+1}w}$, $\gcd(n,w) = 1$; lists of twisted contractions",
              ("Z91", "Z98"), ("IsSDS.exists_channel_twist",)),
    Criterion("Twisted contraction of order $p$", "thm:signedam", r"$\mathbb{Z}_{pw}$, $n = p^e$, $n/p\equiv3\pmod4$",
              ("Z94",), ("ArasuMa.exists_x0_of_a1Base",)),
    Criterion("Centre dichotomy", "thm:dichotomy", r"a quotient $\mathbb{Z}_p\times\mathbb{Z}_r$, $r\nmid n$",
              ("Z93",), ("CentreDichotomy.dichotomy",)),
)

KNOWN = (
    Known("Square sum", "lem:square", r"$s^2 = k+\lambda(v-1)$.", ("gordon",), ("IsSDS.sum_sq",)),
    Known("Contraction", "lem:contraction",
          r"Coset sums: $|a|\le c$, sum $s$, square sum $k+\lambda(c-1)$, autocorrelation $\lambda c$.",
          ("he-wu", "gordon"), ("IsSDS.contract_sq", "IsSDS.contract_autocorr")),
    Known("Turyn", "thm:turyn", r"$p$ self-conjugate modulo $\exp H$, $p^{2j}\mid n$: coset sums agree modulo $p^j$.",
          ("turyn", "lander", "he-wu"), ("IsSDS.contract_congr_pow",)),
    Known("Ma's lemma", "thm:ma", r"On $\mathbb{Z}_{p^j}\times K$, $p^{2b}\mid n$: $a(h+u)\equiv a(h)\pmod{p^b}$, so $p^b\le 2c$.",
          ("ma-thesis", "tan", "arasu-hollon"), ("General.ma_dvd_contract_sub",)),
    Known("published form", "res:ma", r"$z = p^bX_1+PX_2$ for a cyclic Sylow $p$-subgroup.", ("ma-thesis",), (),
          indent=True),
    Known("Mod-$q$ vanishing", "thm:modq", r"$q\mid n$, $\psi$ into characteristic $q$ with $\sum_x\psi(x) = 0$: $\psi(D)\psi(D^{(-1)}) = 0$.",
          ("pott", "lander"), ("IsSDS.charSum_mul_charSum_neg",)),
    Known("Self-conjugate values", "thm:selfconjvalue",
          r"$n = m^2$, primes of $m$ self-conjugate modulo $d$: order-$d$ characters give $\varepsilon m\zeta^i$.",
          ("turyn", "tan"), ("ImageSearch.exists_tv_eq",)),
    Known("published form", "res:selfconjvalue", r"All nontrivial characters, the condition modulo $\exp Q$.",
          ("turyn", "tan"), (), indent=True),
    Known("McFarland's sub-difference set theorem", "thm:descent", r"$m = q^j$, $q$ self-conjugate: $(a-b)/m$ is a signed difference set on $H$.",
          ("mcfarland90", "miller"), ("IsSDS.hasSDS_divided",)),
    Known("published form", "res:descent", r"Every $m$ with $m^2\mid n$, given $a\equiv b\pmod m$ within $m$ of $b$.",
          ("mcfarland90", "miller"), (), indent=True),
    Known("McFarland's multipliers", "thm:mcfarland",
          r"$\gcd(v,n) = 1$: a translate is fixed by every $t\equiv p^{f_p}\pmod{\exp G}$, $p\mid n$.",
          ("mcfarland-thesis", "gordon", "tan"), ("IsSDS.exists_translate_fixed'",)),
    Known("integer form", "res:mcfarland", r"Every $D\in\mathbb{Z}[G]$ with $DD^{(-1)}\equiv n\pmod G$.",
          ("mcfarland-thesis", "lander"), ("exists_translate_fixed_of_autocorr'",), indent=True),
    Known("contracted form", "thm:contracted", r"The same for coset sums on $H$ with $\gcd(|H|,n) = 1$.",
          ("lander", "agz"), ("IsSDS.exists_translate_fixed_contract'",), ("C10", "C16"), indent=True),
    Known("Self-conjugate exemption", "thm:exempt",
          r"No condition at a self-conjugate $p$ dividing $n$ to an even power.",
          ("gordon-schmidt", "arasu-xiang"), ("IsSDS.exists_translate_fixed_contract_selfConj",)),
    Known("published form", "res:exempt", r"Without the parity hypothesis.", ("gordon-schmidt", "arasu-xiang"), (),
          indent=True),
    Known("Partial multipliers", "thm:partial",
          r"$n = n_1n_2$, $t\equiv p^{f_p}$ for $p\mid n_1$, a size bound and a point-mass test: $a$ fixed by $t$.",
          ("mcfarland-thesis", "leung-ma-schmidt14", "gordon-schmidt"), ("MF.exists_multiplier_of_partial",)),
    Known("published form", "res:partial", r"$S = (a^{(t)}a^{(-1)}-\mu H)/n_1$ has $SS^{(-1)} = n_2^2$.",
          ("mcfarland-thesis", "leung-ma-schmidt14", "gordon-schmidt"), (), indent=True),
    Known("Schmidt's bound", "thm:fbound", r"Field descent on $\mathbb{Z}_u$ along a chain to $F$: $\phi(u)\,n\le uFc^2$.",
          ("schmidt-lnm", "tan"), ("IsSDS.totient_mul_le_of_chain",)),
    Known("Kronecker descent", "thm:kronecker",
          r"On $\mathbb{Z}_p$: a translate is fixed by $t$ of odd order with $t\equiv q^f$ for the primes $q\neq p$ of $n$.",
          ("arasu-ma98", "leung-schmidt"), ("IsSDS.exists_translate_fixed_of_prime",)),
    Known("Baumert's method", None, r"Spectral decision on cyclic groups, level by level; a search.",
          ("baumert",), ("not_hasSDS_of_cycSearch",), ("C52",)),
    Known("Wilbrink", "thm:wilbrink", r"$v$ odd, $n\equiv2\pmod4$, $\gcd(v,n) = 1$, $2$ a multiplier: $2k+1 = v$ or $2k = v+1$.",
          ("wilbrink", "arasu-wilbrink"), ("IsSDS.wilbrink_two",)),
    Known("Partial difference sets", "thm:pds", r"$P = P^{(-1)}$, $0\notin P$, $\lambda_P-\mu_P = 2$: $P-[0]$ is a signed difference set.",
          ("he-wu",), ("IsPDS.isSDS_minusZero",)),
    Known("the case $-1$", "rem:pds", r"$\lambda_P-\mu_P = -1$: $P-(G-P-[0])$ is a signed difference set.", ("hrs", "hcg"), (),
          indent=True),
)


def tex_row(cells: list[str], kinds: str) -> str:
    """A table row; a cell of a p column is set ragged right (without the array package)."""
    return " & ".join(r"\raggedright " + c if f == "p" and c else c for c, f in zip(cells, kinds)) + r"\tabularnewline"


def tex_lean(name: str) -> str:
    """A Lean name in \\lean{}, breakable after its dots and underscores."""
    return r"\lean{" + name.replace("_", r"\_\allowbreak ").replace(".", r".\allowbreak ") + "}"


ENV_REF = {"theorem": "Thm.", "proposition": "Prop.", "corollary": "Cor.", "lemma": "Lemma", "result": "Result",
           "remark": "Rem.", "example": "Ex."}  # by environment; a trailing "d" (the dagger forms) is dropped
ENV_OF: dict[str, str] = {}


def env_of(label: str) -> str | None:
    """The environment that carries `label` in the sections (the statements keep their labels when their kind changes)."""
    if not ENV_OF:
        pat = re.compile(r"\\begin\{(" + "|".join(ENV_REF) + r")d?\}[^\n]*(?:\n)?[^\n]*?\\label\{([^}]*)\}")
        for f in sorted((HERE / "sections").glob("*.tex")):
            for m in pat.finditer(f.read_text(encoding="utf-8")):
                ENV_OF.setdefault(m.group(2), m.group(1))
    return ENV_OF.get(label)


def ref(label: str) -> str:
    env = env_of(label)
    kind = ENV_REF[env] if env else "Result" if label in RESULTS else REF[label.split(":")[0]]
    return kind + r"~\ref{" + label + "}"


def primary(factors: list[int]) -> list[int]:
    """The prime-power factors of the abelian group with these cyclic factors, sorted."""
    out = []
    for m in factors:
        p = 2
        while m > 1:
            q = 1
            while m % p == 0:
                m, q = m // p, q * p
            if q > 1:
                out.append(q)
            p += 1
    return sorted(out)


def tex_group(factors: list[int]) -> str:
    parts, i = [], 0
    while i < len(factors):
        j = i
        while j < len(factors) and factors[j] == factors[i]:
            j += 1
        m = str(factors[i]) if factors[i] < 10 else "{" + str(factors[i]) + "}"
        parts.append(r"\mathbb{Z}_" + m + (f"^{j - i}" if j - i > 1 else ""))
        i = j
    return "$" + r"\times".join(parts) + "$"


def tex_case(v: int, k: int, lam: int, g: list[int]) -> str:
    return f"$({v},{k},{lam})$, " + tex_group(g)


def parse_key(key: str) -> tuple[int, int, int, list[int]]:
    v, k, lam, g = KEY.match(key).groups()
    return int(v), int(k), int(lam), [int(x) for x in g.split(",")]


def example_case(label: str, rows: list[dict]) -> tuple[int, int, int, list[int]]:
    """The first case of the Example `label` in the sections, found in the baseline table with no set."""
    text = "".join((HERE / "sections" / f"{s}.tex").read_text(encoding="utf-8") for s in LABEL_TEXT)
    body = re.search(r"\\begin\{example\}\\label\{" + re.escape(label) + r"\}(.*?)\\end\{example\}", text, re.S).group(1)
    m = EXAMPLE_CASE.search(body)
    v, k, lam = map(int, m.group(1, 2, 3))
    group = m.group(4).split("=")[0]
    want = primary([int(f) for f, e in GROUP_FACTOR.findall(group) for _ in range(int(e or 1))])
    found = [parse_key(r["key"]) for r in rows if KEY.match(r["key"])]
    hits = [c for c, r in zip(found, rows) if c[:3] == (v, k, lam) and primary(c[3]) == want and r["status"] == nums.NONE]
    assert len(hits) == 1, (label, v, k, lam, want, hits)
    return hits[0]


def lean_ok(label: str | None, names: tuple[str, ...], claims: tuple[str, ...], known: set[str], in_rows: set[str]) -> None:
    """Each name is one appendix.py lists for `label` (or one of `claims`, or one the section text names), and is declared."""
    listed = set(appendix.CLOSER.get(label, [])) if label else set()
    cl = appendix.lean_names()
    stmt_claims = next((c for _, lab, c in appendix.statements() if label and lab == label), [])
    for c in (*stmt_claims, *claims):
        listed.update(cl.get(c, []))
    text = "".join((HERE / "sections" / f"{s}.tex").read_text(encoding="utf-8") for s in LEAN_TEXT)
    for n in names:
        named = n.replace("_", r"\_") in text
        # Lean names left the running text (structure review Ap4): a name only has to be declared in the library.
        assert n.split(".")[-1] in known | in_rows, (label, n, "not declared")


def reach_rows() -> dict[str, dict]:
    """The reach tests by name: numbers at the baseline, the label from the working file."""
    base = {r["name"]: r for r in csv.DictReader(io.StringIO(nums.baseline_text(REACH)), delimiter="\t")}
    work = {r["name"]: r for r in csv.DictReader((HERE / "data" / "reach.tsv").open(encoding="utf-8"), delimiter="\t")}
    assert set(base) == set(work), set(base) ^ set(work)
    for name, r in base.items():
        r["label"] = work[name]["label"]
    return base


def unfinished_on_sets(rows: list[dict]) -> int:
    """The runs of a test on a case with a set (E27, E28) that gave no verdict; none may exclude such a case."""
    exists = {r["id"] for r in rows if r["status"] == nums.EXISTS}
    runs = [r for f in SET_RUNS for r in csv.DictReader((nums.PROBLEM / f).open(encoding="utf-8"), delimiter="\t")
            if r["id"] in exists]
    assert not [r for r in runs if r["verdict"] == KILL], "a test excludes a case with a set"
    return sum(r["verdict"] in NO_VERDICT for r in runs)


def reach_cells(r: dict, notes: list[str]) -> list[str]:
    mark = r"\textsuperscript{$*$}" if r["note"] == TIMEOUTS else ""
    if r["own"] != r["settled"]:  # a letter, not a dagger: the dagger marks statements not formalized (R154 F10)
        mark += r"\textsuperscript{$a$}"
        notes.append(rf"$^a$\,The test of {r['name'].split(', ', 1)[-1]} reproduces {nums.fmt(int(r['own']))} of the "
                     rf"{nums.fmt(int(r['settled']))} cases whose formal proof uses {r['name'].split(', ', 1)[-1]}; the "
                     rf"other {nums.fmt(int(r['settled']) - int(r['own']))} need an orbit search.")
    return [f"{nums.fmt(int(r['reach']))}{mark}", nums.fmt(int(r["unique"]))]


def overview(rows: list[dict], reach: dict[str, dict], known: set[str], in_rows: set[str]) -> str:
    ours = nums.split(rows).ours
    used = [t.name for c in CRITERIA for t in c.tests]
    assert len(used) == len(set(used)) and set(used) <= set(reach), set(used) - set(reach)
    body, notes = [], []
    for c in CRITERIA:
        lean_ok(c.label, c.lean, (), known, in_rows)
        mine = [r for r in ours if r["solution"] in c.settles or (r["lean"].count(".") >= 2 and r["lean"].split(".")[1] in c.settles)]
        assert all(SOLUTION.fullmatch(s) or any(r["lean"].split(".")[1] == s for r in ours) for s in c.settles), c.name
        if c.example:
            case = tex_case(*example_case(c.example, rows)) + r" (Ex.~\ref{" + c.example + "})"
        else:
            case = tex_case(*min(parse_key(r["key"]) for r in mine)) if mine else "---"
        inline = [t for t in c.tests if t.sub is None]
        assert len(inline) <= 1 and (not inline or len(c.tests) == 1), c.name
        nums_cells = reach_cells(reach[inline[0].name], notes) if inline else ["", ""] if c.tests else ["---", "---"]
        lean = ", ".join(tex_lean(n) for n in c.lean)
        body.append(tex_row([f"{c.name}, {ref(c.label)}", c.hypothesis, nums.fmt(len(mine)), *nums_cells, case, lean], OVERVIEW))
        body += [tex_row([r"\quad " + t.sub, "", "", *reach_cells(reach[t.name], notes), "", ""], OVERVIEW)
                 for t in c.tests if t.sub]
    others = sorted((r for name, r in reach.items() if name not in used), key=lambda r: -int(r["reach"]))
    body.append(r"\midrule" + "\n" + r"\multicolumn{7}{@{}l}{\emph{Other criteria: Section~\ref{sec:prelim} and Appendix~\ref{app:technical}}}\\")
    body += [r"\multicolumn{2}{@{}l}{" + f"{r['name']}, {ref(r['label'])}" + "} & "
             + tex_row([nums.fmt(int(r["settled"])), *reach_cells(r, notes), "", ""], OVERVIEW[2:]) for r in others]
    head = r"Criterion & Hypothesis & Settled & Reach & Only it & Example & Lean name\\"
    cols = r"@{}p{0.15\textwidth}p{0.235\textwidth}rrrp{0.16\textwidth}p{0.17\textwidth}@{}"
    return (r"""\begingroup\scriptsize\setlength{\tabcolsep}{3pt}
\begin{longtable}{""" + cols + r"""}
\caption{The criteria of this section and their reach.}\label{tab:overview}\label{tab:reach}\\
\toprule
""" + head + r"""
\midrule
\endfirsthead
\toprule
""" + head + r"""
\midrule
\endhead
""" + "\n".join(body) + r"""
\bottomrule
\multicolumn{7}{@{}p{\textwidth}@{}}{Settled: the cases whose Lean certificate is this criterion's (each case counted once,
Section~\ref{sec:tables}). Reach: the cases without a set that its test alone rules out; Only it: those that no other test of
the table rules out; both computed, not Lean-certified; ---: the test is a search too slow for the whole table.
Example: the case of its Example, else the smallest case it settles. Lean name: the general form first; all in
Appendix~\ref{app:lean}. $^*$\,Lower bound: the scan ran out of time on a few cases. """ + " ".join(dict.fromkeys(notes)) + r"""}
\end{longtable}
\endgroup
""")


def known_table(known: set[str], in_rows: set[str]) -> str:
    keys = set(re.findall(r"^@\w+\{([^,]+),", (HERE / "refs.bib").read_text(encoding="utf-8"), re.M))
    body = []
    for k in KNOWN:
        assert set(k.cites) <= keys, (k.name, set(k.cites) - keys)
        lean_ok(k.label, k.lean, k.claims, known, in_rows)
        name = (r"\quad " if k.indent else "") + k.name + (", " + ref(k.label) if k.label else "")
        lean = ", ".join(tex_lean(n) for n in k.lean) or NOT_IN_LEAN
        body.append(tex_row([name, k.statement, r"\cite{" + ",".join(k.cites) + "}", lean], KNOWN_COLS))
    head = r"Result & Statement & Source & Lean name\\"
    cols = r"@{}p{0.2\textwidth}p{0.43\textwidth}p{0.12\textwidth}p{0.21\textwidth}@{}"
    return (r"""\begingroup\scriptsize\setlength{\tabcolsep}{3pt}
\begin{longtable}{""" + cols + r"""}
\caption{The known results we use.}\label{tab:known}\\
\toprule
""" + head + r"""
\midrule
\endfirsthead
\toprule
""" + head + r"""
\midrule
\endhead
""" + "\n".join(body) + r"""
\bottomrule
\multicolumn{4}{@{}p{\textwidth}@{}}{Indented rows: a form of the result above it; a remark headed \emph{proved in} gives the
published form, proved on paper only. Lean name: the theorem that states it as printed (for a search, its certificate); all in
Appendix~\ref{app:lean}.}
\end{longtable}
\endgroup
""")


# --- The reframed paper: one reach table per family section, and the introduction's table by family --------------------

# Labels of statements frame.md adds that the paper does not have yet; the rewrite creates them (until then \ref prints ??).
PLANNED: dict[str, str] = {}  # empty since step C7 (thm:doubling, thm:transfer exist)
# Our "none" Solutions no family section settles: small cases (Lemma contraction, exhaustion, lift; §2, §10) and
# Baumert's spectral search (§9, searches).
UNPLACED = ("Z1", "Z2", "Z26", "Z33", "Z41", "Z76")
# Cases settled per family: the macros of build/sieve.tex (sieve.py), by section
SIEVE = {3: "sieveCounting", 4: "sieveCharacters", 5: "sievePrimeOnce", 6: "sieveDescent", 7: "sieveLines",
         8: "sieveConstructions"}
FAMILY_COLS = "ppppr"
SIEVE_PLACEHOLDER = r"\todo{sieve}"
NOT_243 = r"SDS\((?!243,242,161,)"  # Z67 without the exponent-27 rows


@dataclass(frozen=True)
class Item:
    """A statement named in the introduction's family table: a short name, its label, its classical source."""
    name: str
    label: str | None = None
    cites: tuple[str, ...] = ()


@dataclass(frozen=True)
class Family:
    section: int
    title: str
    main: tuple[Criterion, ...]  # its reach table, upper block: the section's criteria
    appendix: tuple[Criterion, ...]  # lower block: its criteria in Appendix B
    classical: tuple[Item, ...]  # the Results it states (cited)
    signed: tuple[Item, ...]  # ours: signed forms of classical results
    new: tuple[Item, ...]  # ours
    fails: tuple[Item, ...] = ()  # classical results that fail for signed difference sets


def crit(name, label, hypothesis, settles, lean=(), **kw) -> Criterion:
    return Criterion(name, label, hypothesis, settles, lean, **kw)


FAMILIES = (
    Family(3, "Counting conditions",
           main=(
               crit("Support parity", "thm:parity", r"$v$ odd, $\lambda$ even; the zero count $d = v-k$",
                 ("Z11",), ("IsSDS.exists_zeros_of_parity",), example="ex:parity", tests=(Test("Support parity"),)),
               crit("Complement bounds", "thm:complement", r"$s$ large: minus points counted on $1-D\ge0$",
                 ("ComplementRows",), ("General.complement_bounds",), example="ex:complement",
                 tests=(Test("Complement positivity"),)),
               crit("One zero", "res:onezero", r"$k = v-1$, $n = m^2\equiv1\pmod4$: $m$ divides $v$",
                 ("Z120",), ("General.IsSDS.dvd_of_oneZero",)),
           ),
           appendix=(
               crit("Planar zero sets", "thm:planar",
                 r"$v$ odd, $\lambda$ even, $d(d-1) = v-1$; $x\mapsto 2^jx$ of order $3$ without fixed points",
                 ("Z97",), tests=(Test("Planar zero sets"),)),
               crit("Full weight", "cor:fullweight", r"$k = v-1$, $v$ odd, $\lambda\equiv v-2\pmod 4$", ("Z67",), where=NOT_243),
               crit("Exponent $27$", "prop:exp27", r"$(243,242,161)$; $27G = 0$, an element of order $\ge9$", ("Z67",),
                 where=r"SDS\(243,242,161,"),
               crit("The $(256,246,182)$ case", "thm:twotorsion", r"$(256,246,182)$; a subgroup $\mathbb{Z}_2^4$",
                 ("TwoTorsionRows",), tests=(Test("The $(256,246,182)$ case"),)),
           ),
           classical=(Item(r"Wallis and Whiteman's support condition for $\lambda = 0$", None, ("wallis-whiteman",)),),
           signed=(Item("support parity", "thm:parity"),),
           new=(Item("complement bounds", "thm:complement"),)),
    Family(4, "Self-conjugacy and character values",
           main=(
               crit("Turyn's congruence", "thm:turyn", r"$p^{2j}\mid n$, $p$ self-conjugate modulo $\exp H$; moments",
                 ("Z8", "Z9", "TwistSelfConjRows"), ("IsSDS.contract_congr_pow",),
                 tests=(Test("Turyn's congruence; moments"),)),
               crit("Turyn's congruences combined", "thm:turyn", r"Turyn's congruences combined, with $|a|\le c$",
                 ("Z22",), ("not_hasSDS_of_compositeModulus",), claims=("C23",),
                 tests=(Test("Several self-conjugate primes"),)),
               crit("Interval bound", "prop:box", r"Turyn's congruence modulo $p^j$ with $|a|\le c$",
                 ("Z10",), ("not_hasSDS_of_box",), tests=(Test("Box bound"),)),
               crit("Self-conjugate values", "thm:selfconjvalue",
                 r"$n = m^2$, primes of $m$ self-conjugate modulo $d$; a search on images",
                 ("Z62",), ("ImageSearch.exists_tv_eq",)),
               crit("McFarland's sub-difference set theorem", "thm:descent", r"$m = q^j$, $q$ self-conjugate, $m^2\mid n$: a smaller set",
                 ("Z61",), ("IsSDS.hasSDS_divided",)),
               crit("Rigidity", "thm:rigid", r"$n = q^2$, primes of $q$ self-conjugate; a search on a lift",
                 ("Z60", "Z105", "Z118"), ("Rigid.eq_rigid",)),
               crit("Ma's lemma", "thm:ma", r"$\mathbb{Z}_{p^j}\times K$, $p^{2b}\mid n$, $p$ self-conjugate modulo $\exp K$",
                 ("Z24",), ("General.ma_dvd_contract_sub",), tests=(Test("Ma's lemma"),)),
               crit(r"Divisibility $p\mid\lambda c$", "prop:maedge", r"Ma's setting, cyclic Sylow $p$-subgroup of order $\ge p^2$, $p^2\mid n$",
                 ("Z35",), ("General.ma_dvd_lam_mul",),
                 tests=(Test("Ma's lemma at its edge"),)),
               crit("Several self-conjugate primes", "cor:macomb", r"Ma's setting and self-conjugate $q_i$ with $q_i^{2j_i}\mid n$",
                 ("Z48",), ("maCombRule",), tests=(Test("Ma's lemma with a second modulus"),)),
               crit("Halving", "thm:halving", r"an involution $h$ with $D(x+h)\equiv D(x)\pmod 2$",
                 ("Z29", "Z37", "Z40", "Z69", "Z32"), ("hasSDS_half_of_parity",), example="ex:halving",
                 tests=(Test("Halving, parity form", "parity form"), Test("Halving, the halved row", "the halved row"))),
               crit("Divided contraction", "prop:divided", r"Ma's setting with $b\ge1$: coset sums divided by $p$",
                 ("Z39", "Z42", "Z43", "Z63"), ("General.ma_exists_divided",),
                 tests=(Test("Divided contraction, value counts", "value counts"),)),
               crit(r"Quotients of exponent $2$, $4$ and $3$", "thm:smallexp", r"a quotient of exponent $2$, $4$ or $3$",
                 ("Z17", "Z18", "Z19"),
                 ("not_hasSDS_of_realChars", "not_hasSDS_of_gaussChars", "not_hasSDS_of_eisensteinChars"),
                 tests=(Test("Characters of exponent $2$", "exponent $2$"), Test("Characters of exponent $4$", "exponent $4$"),
                        Test("Characters of exponent $3$", "exponent $3$"))),
               crit("Sylow divisibility", "thm:sylow", r"a quotient of order $p^t$, $p^e\mid n$",
                 ("Z25",), ("General.sylow_odd_quot",), example="ex:sylow", tests=(Test("Sylow divisibility"),)),
               crit("Cube rule", "thm:cube", r"$n = pm^2$, $p\equiv1$, primes of $m\equiv2\pmod3$; a quotient $\mathbb{Z}_3^r$",
                 ("Z74",), ("General.cube_rule",), example="ex:cube", tests=(Test("Cube rule"),)),
           ),
           appendix=(
               crit("Marked counts", "prop:marked", r"the setting of the interval bound; a linear certificate per residue class",
                 ("Z16", "Z38"), tests=(Test("Marked counts per coset"),)),
               crit("Coset-type weights", "thm:defect", r"Ma's setting; a linear certificate on coset-type weights",
                 ("Z46",), tests=(Test("Coset types on a Ma quotient"),)),
               crit("Block structure", "thm:block", r"$n = p^{2a}$, $p$ self-conjugate modulo $\exp(G/U)$; Props.~\ref{prop:blockB}--\ref{prop:blockZ}",
                 ("Z65",)),
               crit("Even coset sums", "thm:rulee", r"a quotient $\mathbb{Z}_4\times\mathbb{Z}_8\times V$, $|V|$ odd, $4\mid n$",
                 ("Z68",), tests=(Test("Rule E"),)),
               crit("Parity from cyclic quotients", "thm:edge", r"a non-cyclic Sylow $2$-subgroup; surjections with (A1); block bound",
                 ("Z66",)),
               crit("One nonzero difference", "prop:sc2", r"$n = 4^e$, a quotient $\mathbb{Z}_{2^l}$: one active slice",
                 ("Z73",), tests=(Test("Slice profiles at $n = 4^e$"),)),
               crit("Ma's lemma along the tower", "rem:matower", r"Ma's lemma repeated up $\mathbb{Z}_{p^m}\times K$; value lists", ("Z64",)),
               crit("Normal form along $P$", "thm:epattern", r"Ma's setting with $b\ge1$, fibres $c<p^b$: no admissible pattern",
                 ("Z112",)),
           ),
           classical=(Item("Turyn's congruence", "thm:turyn", ("turyn",)),
                      Item("self-conjugate values", "thm:selfconjvalue", ("turyn",)),
                      Item("McFarland's sub-difference set theorem", "thm:descent", ("mcfarland90",)),
                      Item("Ma's lemma", "thm:ma", ("ma-thesis",)),
                      Item("several self-conjugate primes", "cor:macomb", ("turyn",))),
           signed=(Item("rigidity", "thm:rigid", ("agz",)),
                   Item("halving", "thm:halving", ("arasu98", "schmidt-smith"))),
           new=(Item("interval bound", "prop:box"), Item(r"the divisibility $p\mid\lambda c$", "prop:maedge"),
                Item("divided contraction", "prop:divided"), Item(r"quotients of exponent $2$, $4$ and $3$", "thm:smallexp"),
                Item("Sylow divisibility", "thm:sylow"), Item("cube rule", "thm:cube"))),
    Family(5, r"Primes dividing $n$ exactly once",
           main=(
               crit("Wilbrink's theorem", "thm:wilbrink", r"$v$ odd, $n\equiv2\pmod4$, $\gcd(v,n) = 1$, $2$ a multiplier",
                 ("Z82",), ("IsSDS.wilbrink_two",), tests=(Test("Wilbrink at $2$"),)),
               crit("Large primes", "cor:ruleP", r"$v = pw$, $p\nmid w$, $p\,\|\,n$, $3\le w\le p-2$",
                 ("G3Rows",), ("Slice.not_hasSDS_of_large_prime",), example="ex:ruleP", tests=(Test("Rule P"),)),
               crit("Slice weights", "cor:ruleW", r"$p\,\|\,n$, $p\,\|\,v$: slice weights; a search", ("G3WRows",), ("General.slice_weights",)),
               crit(r"Multipliers for $p\,\|\,n$", "thm:ruleR", r"$p\,\|\,n$, $p\,\|\,v$: a multiplier at $p$; a search",
                 ("G3RRows",), ("General.ruleR_multiplier",), example="ex:ruleR"),
           ),
           appendix=(
               crit("Alternatives modulo $p$", "prop:modqsplit", r"$q\mid n$: mod-$q$ vanishing as exact relations; a lattice search",
                 ("Z79", "Z80", "Z81", "Z106", "Z117")),
           ),
           classical=(Item("mod-$q$ vanishing", "thm:modq", ("pott",)),
                      Item("Wilbrink's theorem", "thm:wilbrink", ("wilbrink", "arasu-wilbrink"))),
           signed=(),
           new=(Item("slice congruences", "thm:slice"), Item("large primes", "cor:ruleP"), Item("slice weights", "cor:ruleW"),
                Item(r"a multiplier theorem for $p\,\|\,n$", "thm:ruleR"))),
    Family(6, "Field descent and multipliers",
           main=(
               crit("Schmidt's bound", "thm:fbound", r"a quotient $\mathbb{Z}_u$; field descent along a chain to $F$",
                 ("Z36",), ("IsSDS.totient_mul_le_of_chain",),
                 tests=(Test("Schmidt's bound, one step", "one step"), Test("Schmidt's bound, chains", "chains"))),
               crit("The $F$-bound from multipliers", "thm:unram", r"a quotient $\mathbb{Z}_u$, $\gcd(u,n) = 1$, multipliers $1+Fj$",
                 ("Z30",), ("IsSDS.totient_mul_le",), example="ex:unram", tests=(Test("Unramified field descent"),)),
               crit("Kronecker descent", "thm:kronecker", r"a quotient $\mathbb{Z}_p$; $t$ of odd order, $t\equiv q^f$ for $q\mid n$, $q\neq p$",
                 ("Z75",), ("IsSDS.exists_translate_fixed_of_prime",)),
               crit("Inertia", "thm:inertia", r"$n = p$; a quotient $\mathbb{Z}_{pr}$, $p\neq r$ odd primes",
                 ("Z77",), ("General.no_autocorr_inertia",), example="ex:inertia", tests=(Test("Inertia rule"),)),
               crit("McFarland's multipliers", "thm:mcfarland", r"$\gcd(v,n) = 1$: a fixed translate; orbit exhaustion",
                 ("Z15", "Z27", "Z108"), ("IsSDS.exists_translate_fixed'",)),
               crit("Contracted multipliers", "thm:contracted", r"a quotient $H$, $\gcd(|H|,n) = 1$; a coset search",
                 ("Z28", "Z51", "Z113"), ("IsSDS.exists_translate_fixed_contract'",), claims=("C10", "C16")),
               crit("Self-conjugate exemption", "thm:exempt", r"self-conjugate $p\mid n$ to an even power exempt",
                 ("Z31",), ("IsSDS.exists_translate_fixed_contract_selfConj",)),
               crit("Partial multipliers", "thm:partial", r"$n = n_1n_2$, $t\equiv p^{f_p}$ for $p\mid n_1$; a size bound",
                 ("Z52",), ("MF.exists_multiplier_of_partial",)),
               crit("Multiplier theorem with a size condition", "thm:defectmult", r"a part $n_1>v-2s+\lambda$ of $n$, $\gcd(v,n_1) = 1$",
                 ("Z54",), ("IsSDS.exists_fixed_of_defect",)),
               crit(r"Multipliers at a prime dividing $n$ and dividing $v$ exactly once", "thm:ramified", r"$q\,\|\,v$, $q^E\,\|\,n$, $q^{E-1}>v-2s+\lambda$",
                 ("Z53",), ("RM.pow_dvd_cross_ram",)),
               crit("Johnson's theorem", "thm:johnsonA", r"$M_t>\beta$: $t$ a multiplier; orbit exhaustion",
                 ("Z115",), ("JohnsonA.IsSDS.exists_fixed_of_johnsonM",)),
               crit("Forced cosets", "prop:ruleq", r"multipliers fixing $D$; forced cosets of an element of odd order",
                 ("Z57",), ("RuleQ.mul_le_unforced",), tests=(Test("Rule Q, the bound", "the bound alone"),)),
               crit("Forced zeros", "prop:forced", r"a multiplier-fixed translate: free points at one shift",
                 ("Z102", "Z103"), ("IndexQ.not_hasSDS_of_forcedRow", "IndexQ.not_hasSDS_of_forcedSignRow"),
                 claims=("C104", "C105")),
           ),
           appendix=(
               crit("Confinement", "thm:confinement", r"$p^2\mid u$; a translate fixed modulo $P$, checked by levels",
                 ("ConfinementRows",), tests=(Test("Confinement"),)),
               crit("Integer-valued twisted contractions", "thm:intchannel", r"$\mathbb{Z}_{pw}$, $t\equiv1\pmod w$ a primitive root modulo $p$",
                 ("IntegerChannelRows",), tests=(Test("Integer channels"),)),
               crit("Fibre residues", "prop:fibreres", r"a defect multiplier; fibre sums modulo the cycle length; a search",
                 ("Z59",)),
               crit("Restriction to the fixed subgroup", "prop:crosslink", r"$n = m^2$, $\gcd(v,n) = 1$; congruences on $\mathrm{Fix}(t)$, linked",
                 ("Z55",)),
               crit("Orbit fibres", "prop:orbitfibres", r"$n = q^2$, $\gcd(v,q) = 1$; orbit fibres on an image chain", ("Z56",)),
               crit("Quadratic Gaussian periods", "thm:periodpair", r"$E\times\mathbb{Z}_r$, $3E = 0$, $r\in\{7,11\}$, $n = p\equiv1\pmod3$",
                 ("Z58",)),
               crit("Differences along an involution", "prop:splitsearch", r"an involution $p$: $D-D(\cdot+p)$ on a complement; a search",
                 ("Z104",)),
           ),
           classical=(Item("Schmidt's bound", "thm:fbound", ("schmidt-lnm",)),
                      Item("Kronecker descent", "thm:kronecker", ("arasu-ma98",)),
                      Item("McFarland's multiplier theorem", "thm:mcfarland", ("mcfarland-thesis",)),
                      Item("contracted multipliers", "thm:contracted", ("lander",)),
                      Item("self-conjugate exemption", "thm:exempt", ("gordon-schmidt", "arasu-xiang")),
                      Item("partial multipliers", "thm:partial", ("mcfarland-thesis", "leung-ma-schmidt14"))),
           signed=(Item("point-mass lemma", "lem:pointmass"),
                   Item("multiplier theorem with a size condition", "thm:defectmult"),
                   Item(r"multipliers at a prime dividing $n$ and dividing $v$ exactly once", "thm:ramified", ("miller",))),
           new=(Item("the $F$-bound from multipliers", "thm:unram"), Item("inertia", "thm:inertia"), Item("forced cosets", "prop:ruleq"),
                Item("forced zeros", "prop:forced")),
           fails=(Item("Hall's First Multiplier Theorem", "ex:fmt", ("hall-ryser51",)),
                  Item("Hall's Second Multiplier Theorem", "ex:smt"), Item("the multiplier conjecture", "ex:multconj"),
                  Item("Johnsen's theorem on $-1$", "ex:johnsen", ("johnsen64",)))),
    Family(7, "Several quotients and twisted contractions",
           main=(
               crit("Line-sum test", "thm:ils", r"a quotient $\mathbb{Z}_p^2$: one vector per line; a search",
                 ("Z44", "Z90", "Z109", "Z119"), ("TomographyFlat.sum_contract_flat",)),
               crit("Line sums at $n = p^2$", "thm:tomosq", r"a quotient $\mathbb{Z}_p^2$, $n = p^2$, $cp<q+p-1$, $p\nmid q+1$",
                 ("TomographySquareRows",), ("Tomography.not_hasSDS_sq",), example="ex:tomosq",
                 tests=(Test("Tomography at $n = p^2$"),)),
               crit("Line blocks", "thm:lineblocks", r"$\mathbb{Z}_q^2\times V$, $n = q^2$, $q$ self-conjugate modulo $\exp V$",
                 ("Z83",), ("LineBlocks.IsSDS.fibreTypes",), tests=(Test("Line blocks"),)),
               crit("Tan's twisted contractions", "thm:tan", r"a quotient $\mathbb{Z}_{p^{b+1}w}$, $\gcd(n,w) = 1$; lists of twisted contractions",
                 ("Z91", "Z98"), ("IsSDS.exists_channel_twist",)),
               crit("Twisted contraction of order $p$", "thm:signedam", r"$\mathbb{Z}_{pw}$, $n = p^e$, $n/p\equiv3\pmod4$",
                 ("Z94",), ("ArasuMa.exists_x0_of_a1Base",)),
           ),
           appendix=(
               crit("$\\mathbb{Z}_3^2$ coset counts", "thm:z3z3", r"$\mathbb{Z}_3^2\times V$, $9\mid n$, $3$ self-conjugate modulo $\exp V$",
                 ("Z84",), tests=(Test("$\\mathbb{Z}_3^2$ coset counts"),)),
               crit("One non-constant coset per line", "prop:ownership", r"$\mathbb{Z}_p^2\times V$, $p^2\mid n$; a pigeonhole on the points under the lines",
                 ("Z85",)),
               crit("Line signs", "prop:ruleD", r"$\mathbb{Z}_p^2\times V$, $n = p^2m^2$; line signs; a search", ("Z86",)),
               crit("Fixed translate or constant residues", "thm:dichotomy", r"a quotient $\mathbb{Z}_p\times\mathbb{Z}_r$, $r\nmid n$", ("Z93",)),
               crit(r"Differences of twisted contractions on $\mathbb{Z}_p\times\mathbb{Z}_r$", "prop:ruleT", r"a quotient $\mathbb{Z}_p\times\mathbb{Z}_r$, $r\nmid n$: no twisted contraction; a search",
                 ("Z87",)),
               crit("Join, kernel of order $2$", "prop:join2", r"complete lists of contractions and twisted contractions", ("Z99",)),
               crit("Join, kernel $\\mathbb{Z}_2^2$", "prop:join4", r"complete lists; four twisted contractions joined", ("Z88", "Z107", "Z114")),
               crit("Joins, kernels of order $8$", "prop:join8", r"$\mathbb{Z}_2^3$ or $\mathbb{Z}_2\times\mathbb{Z}_{4w}$; complete lists",
                 ("Z95", "Z116", "Z121")),
               crit("Halved join", "prop:halvedjoin", r"Ma's setting at $p = 2$, $n = 4m^2$, $m^2 = q^e$", ("Z70",)),
               crit("Kernel of order $2$, $\\lambda$ of either sign", "prop:oddfibre", r"a kernel $\{0,u\}$, $\gcd(|V|,n) = 1$; complete lists", ("Z71",)),
               crit("Normal form over a $2$-group", "prop:twoadic", r"$U\times\mathbb{Z}_r$, $U$ a $2$-group, $n = q^2$", ("Z89",)),
               crit("Even differences on $\\mathbb{Z}_2\\times V$", "prop:spike", r"$\mathbb{Z}_2\times V$, $n = R^2$, $R$ even, $\gcd(|V|,n) = 1$", ("Z72",)),
           ),
           classical=(Item("Iiams--Liebler--Smith", "thm:ils", ("ils",)), Item("Tan's twisted contractions", "thm:tan", ("tan",))),
           signed=(Item("Arasu--Ma", "thm:signedam", ("arasu-ma01",)),),
           new=(Item("line sums at $n = p^2$", "thm:tomosq"), Item("line blocks", "thm:lineblocks"))),
    Family(8, "Constructions", main=(), appendix=(),
           classical=(Item("partial difference sets", "thm:pds", ("he-wu",)),),
           signed=(Item("doubling", "thm:doubling", ("almnr06",)),),
           new=(Item("transfer theorem", "thm:transfer", ("davis-jedwab", "dillon85", "hagita-schmidt")),
                Item("affine $R-N$", "thm:rdsminus"), Item("signed combinations of an RDS", "thm:rdscomb"),
                Item("skew Hadamard minus a PDS", "prop:skewpds"))),
)


def module(r: dict) -> str | None:
    """The Lean row module of a row (the second component of its Lean name), if any."""
    return r["lean"].split(".")[1] if r["lean"].count(".") >= 2 else None


def credited(c: Criterion, ours: list[dict]) -> list[dict]:
    """Our rows whose Solution or Lean row module `c` settles, restricted to `c.where`."""
    return [r for r in ours if (r["solution"] in c.settles or module(r) in c.settles)
            and (c.where is None or re.match(c.where, r["key"]))]


def paper_labels() -> set[str]:
    return {m for s in LABEL_TEXT for m in LABEL.findall((HERE / "sections" / f"{s}.tex").read_text(encoding="utf-8"))}


SIEVE_TSV = HERE / "data" / "sieve.tsv"  # sieve.py's output: per case its credited family and criterion
SIEVE_BASIS_SCAN = "scan"  # sieve.py's Basis.SCAN: credited to a scan of an earlier family than its Lean proof's
SEARCH_SECTION = "C"  # sieve.py's FAMILY_SECTION of the direct searches
FAMILY_REF = {6: r"\S\S\ref{sec:family6}, \ref{sec:multipliers}"}  # the family of two sections
REACH_COLS = "pprrrp"  # the combined table's column kinds
NO_TEST = "---"
PER_CASE = "per case"
# Sieve criteria whose cases the sieve counts in another family than the row that holds their Lean certificate: the
# Z2-twist (C45, ex:twist; 2 cases, Lean module TwistSelfConjRows, in the Turyn row) is counted with thm:tomosq in Section 7.
SIEVE_ROW = {"twist": "Line sums at $n = p^2$"}
TWIST_MODULE, TWIST_CRITERION, TWIST_EXAMPLE = "TwistSelfConjRows", "twist", "ex:twist"  # its cases get a note in tab:reach
SETS_FOUND = ("Z3", "Z4", "Z5", "Z6", "Z7", "Z12", "Z13", "Z20", "Z34", "Z49", "Z50", "Z96", "Z101", "Z110")

# Rows of the combined table beyond the families' own: Baumert's search (the sieve counts it in Section 6), the direct
# searches of Appendix C and the constructions of Section 8. None has a reach test.
EXTRA_MAIN = {
    6: (crit("Baumert's method", "app:searches",
             r"$G$ cyclic: existence decided level by level over the divisors of $v$; a search",
             ("Z76",), ("not_hasSDS_of_cycSearch",), claims=("C52",)),),
}
SEARCH_ROWS = (
    crit("Exhaustion", "app:searches", r"all sign patterns on $G$", ("Z1",)),
    crit("Contraction, then a search", "lem:contraction", r"coset sums on a quotient; a search", ("Z2", "Z26", "Z41")),
    crit("Contraction, then a lift", "lem:contraction", r"coset sums on a quotient, lifted coset by coset", ("Z33",),
         ("not_hasSDS_of_lift",), claims=("C103",)),
)
CONSTRUCTION_ROWS = (
    crit("Partial difference sets", "thm:pds", r"$P = P^{(-1)}$, $0\notin P$, $\lambda_P-\mu_P = 2$: the set $P-[0]$",
         ("Z14", "Z111"), ("IsPDS.isSDS_minusZero",)),
    crit("Affine $R-N$", "thm:rdsminus", r"an affine relative difference set $R$, $q = (m+1)^2$", ("Z21",),
         ("IsRDS.isSDS_rMinusN_affine_sq",)),
    crit("Signed combinations of a relative difference set", "thm:rdscomb", r"$R$ semiregular or affine", ("Z23",),
         ("isSDS_rMinusN_semiregular",), claims=("C30",)),
    crit("The sets found", "sec:setsfound", r"a set, checked directly", SETS_FOUND),
)


def sieve_credits(ours: list[dict], crits: list[Criterion]) -> dict[str, int]:
    """Cases the sieve (data/sieve.tsv) credits to each row of the combined table, by the row's name. A case credited to
    the criterion of its own Lean proof goes to the row that holds it; one credited to a scan of an earlier family goes
    to the row that holds the cases of that criterion, which must be a single row."""
    with SIEVE_TSV.open(encoding="utf-8", newline="") as f:
        sieved = {r["id"]: r for r in csv.DictReader(f, delimiter="\t")}
    assert set(sieved) == {r["id"] for r in ours}, "data/sieve.tsv does not list exactly our cases: run sieve.py first"
    row_of: dict[str, str] = {}
    for c in crits:
        for r in credited(c, ours):
            assert r["id"] not in row_of, (c.name, r["id"], row_of.get(r["id"]))
            row_of[r["id"]] = c.name
    assert set(row_of) == set(sieved), sorted(set(sieved) - set(row_of))[:5]
    rows_of_key: dict[str, set[str]] = {}
    for i, s in sieved.items():
        rows_of_key.setdefault(s["lean_criterion"], set()).add(row_of[i])
    out: dict[str, int] = {c.name: 0 for c in crits}
    for i, s in sieved.items():
        if s["basis"] == SIEVE_BASIS_SCAN:
            (name,) = rows_of_key[s["criterion"]]
        else:
            assert s["criterion"] == s["lean_criterion"], i
            name = SIEVE_ROW.get(s["criterion"], row_of[i])
        out[name] += 1
    return out


def sieve_family_counts() -> dict[str, int]:
    """Cases per sieve family (data/sieve.tsv's `family`: a section number, or C for the direct searches)."""
    with SIEVE_TSV.open(encoding="utf-8", newline="") as f:
        out: dict[str, int] = {}
        for r in csv.DictReader(f, delimiter="\t"):
            out[r["family"]] = out.get(r["family"], 0) + 1
    return out


def reach_table_all(ours: list[dict], rows: list[dict], reach: dict[str, dict], known: set[str], in_rows: set[str],
                    labels: set[str]) -> str:
    """The combined table tab:reach (decision D2): every family's criteria, then the direct searches and the
    constructions, with the cases the sieve credits to each row."""
    blocks: list[tuple[str, str, tuple[Criterion, ...], tuple[Criterion, ...]]] = []  # sieve family, heading, main, appendix
    for f in FAMILIES:
        if f.main or f.appendix:
            blocks.append((str(f.section), FAMILY_REF.get(f.section, rf"\S\ref{{sec:family{f.section}}}") + f" {f.title}",
                           f.main + EXTRA_MAIN.get(f.section, ()), f.appendix))
    blocks.append((SEARCH_SECTION, r"Appendix~\ref{app:searches}: direct search", SEARCH_ROWS, ()))
    blocks.append(("8", r"\S\ref{sec:family8} Constructions", CONSTRUCTION_ROWS, ()))
    crits = [c for _, _, main, app in blocks for c in (*main, *app)]
    assert len({c.name for c in crits}) == len(crits)
    credit, per_family = sieve_credits(ours, crits), sieve_family_counts()
    assert sum(credit.values()) == len(ours)
    extra = {c.name for cs in (*EXTRA_MAIN.values(), SEARCH_ROWS, CONSTRUCTION_ROWS) for c in cs}
    width = len(REACH_COLS)
    body, notes, twist_rows = [], [], []
    for n, (family, heading, main, app) in enumerate(blocks):
        total = sum(credit[c.name] for c in (*main, *app))
        assert total == per_family.get(family, 0), (heading, total, per_family.get(family, 0))
        body.append((r"\midrule" + "\n" if n else "") + r"\multicolumn{" + str(width) + r"}{@{}l}{\textbf{" + heading
                    + r"}}\\")
        for block, cs in (("main", main), ("appendix", app)):
            if block == "appendix" and cs:
                body.append(rf"\multicolumn{{{width}}}{{@{{}}l}}{{\quad\emph{{In Appendix~\ref{{app:technical}}}}}}\\")
            for c in cs:
                assert c.label in labels, (c.name, c.label, "no such label")
                mine = credited(c, ours)  # may be empty: its cases are all decided in version 2.0
                inline = [t for t in c.tests if t.sub is None]
                assert len(inline) <= 1 and (not inline or len(c.tests) == 1), c.name
                cells = reach_cells(reach[inline[0].name], notes) if inline else ["", ""] if c.tests else [NO_TEST, NO_TEST]
                example = lean = ""
                if block == "main":
                    if c.lean:
                        lean_ok(c.lean_label or c.label, c.lean, c.claims, known, in_rows)
                        lean = ", ".join(tex_lean(x) for x in c.lean)
                    else:
                        assert c.name in extra, (c.name, "a main row needs its Lean name")
                        lean = PER_CASE
                    if c.example:
                        example = tex_case(*example_case(c.example, rows)) + r" (Ex.~\ref{" + c.example + "})"
                    else:
                        example = tex_case(*min(parse_key(r["key"]) for r in mine)) if mine else NO_TEST
                else:
                    assert not c.lean and not c.example, (c.name, "Example and Lean name only for main rows")
                del lean  # checked above; Lean names stand in the index only (structure review Mt13, Ap4)
                twist = [r for r in mine if module(r) == TWIST_MODULE]
                if twist:  # a letter, as the other notes (lane 5 M6 of the final review)
                    twist_rows.append(c.name)
                    notes.append(rf"$^b$\,Including the {nums.fmt(len(twist))} cases of Example~\ref{{{TWIST_EXAMPLE}}}, "
                                 rf"which Table~\ref{{tab:overlap}} assigns to Section~\ref{{sec:family7}}.")
                    assert len(twist) == sum(r["criterion"] == TWIST_CRITERION for r in csv.DictReader(
                        SIEVE_TSV.open(encoding="utf-8"), delimiter="\t"))
                body.append(tex_row([f"{c.name}, {ref(c.label)}", c.hypothesis,
                                     nums.fmt(len(mine)) + (r"\textsuperscript{$b$}" if twist else ""),
                                     *cells, example], REACH_COLS))
                body += [tex_row([r"\quad " + t.sub, "", "", *reach_cells(reach[t.name], notes), ""], REACH_COLS)
                         for t in c.tests if t.sub]
    assert len(twist_rows) == 1, twist_rows
    head = (r"Criterion & Hypothesis & \begin{tabular}[b]{@{}r@{}}Settled\\by proof\end{tabular} & "
            r"\begin{tabular}[b]{@{}r@{}}Excluded by\\its test\end{tabular} & "
            r"\begin{tabular}[b]{@{}r@{}}Excluded by\\no other\end{tabular} & Example\\")
    cols = r"@{}p{0.23\textwidth}p{0.28\textwidth}rrrp{0.15\textwidth}@{}"  # fits the text width at \scriptsize
    legend = (NO_TEST + r""": no test that runs on the whole table (a search, or a
set). Excluded by no other: an upper bound where a test of another criterion did not finish. On the cases that have a
set, """ + nums.fmt(unfinished_on_sets(rows)) + r""" runs of tests did not finish. Settled by proof: among the cases
settled here, those whose formal proof uses the criterion, each case under one criterion. Example: the case of the Example of the criterion, else the smallest case it settles
(""" + NO_TEST + r""": none).""")
    marks = (r" $^*$\,Lower bound: the scan ran out of time on a few cases." if any("$*$" in b for b in body) else "")
    return (r"""\begingroup\scriptsize\setlength{\tabcolsep}{3pt}
\begin{longtable}{""" + cols + r"""}
\caption{The criteria by family.}\label{tab:reach}\\
\toprule
""" + head + r"""
\midrule
\endfirsthead
\toprule
""" + head + r"""
\midrule
\endhead
""" + "\n".join(body) + r"""
\bottomrule
\multicolumn{""" + str(width) + r"""}{@{}p{\textwidth}@{}}{""" + legend + marks + "".join(" " + x for x in dict.fromkeys(notes)) + r"""}
\end{longtable}
\endgroup
""")


def tex_items(items: tuple[Item, ...], keys: set[str], labels: set[str]) -> str:
    out = []
    for it in items:
        assert set(it.cites) <= keys, (it.name, set(it.cites) - keys)
        assert it.label is None or it.label in labels or it.label in PLANNED, (it.name, it.label, "no such label")
        out.append(it.name + (r"~\cite{" + ",".join(it.cites) + "}" if it.cites else "")
                   + (r" (\ref{" + it.label + "})" if it.label else ""))
    return "; ".join(out) or "---"


def families_table(labels: set[str]) -> str:
    keys = set(re.findall(r"^@\w+\{([^,]+),", (HERE / "refs.bib").read_text(encoding="utf-8"), re.M))
    body = []
    for f in FAMILIES:
        signed = tex_items(f.signed, keys, labels) if f.signed else ""
        if f.fails:
            signed = (signed + "; " if signed else "") + r"\emph{fail:} " + tex_items(f.fails, keys, labels)
        new = tex_items(f.new, keys, labels)
        if f.appendix:
            n = len(f.appendix)
            new += f"; Appendix~\\ref{{app:technical}}: {n} {'criterion' if n == 1 else 'criteria'}"
        body.append(tex_row([rf"\S\ref{{sec:family{f.section}}} {f.title}", tex_items(f.classical, keys, labels),
                             signed or "---", new, "\\" + SIEVE[f.section]], FAMILY_COLS))
    placeholders = "".join(rf"\providecommand{{\{SIEVE[f.section]}}}{{{SIEVE_PLACEHOLDER}}}" + "\n" for f in FAMILIES)
    head = r"Family & Classical results & Signed versions & Our new results & Cases settled\\"
    cols = r"@{}p{0.12\textwidth}p{0.23\textwidth}p{0.21\textwidth}p{0.26\textwidth}r@{}"
    return (r"""% The introduction's results by family (overview.py). Cases settled: the sieve's macros (build/sieve.tex, sieve.py,
% the census of section 9); \input it before this file. Where it does not define one, the placeholder below prints
% \todo{sieve}. Sections are \ref{sec:family<n>} (labels the rewrite creates).
""" + placeholders + r"""\begin{table}[t]
\caption{The results by method family.}\label{tab:families}
\begingroup\scriptsize\setlength{\tabcolsep}{3pt}
\begin{tabular}{""" + cols + r"""}
\toprule
""" + head + r"""
\midrule
""" + "\n".join(body) + r"""
\bottomrule
\end{tabular}
\endgroup
\end{table}
""")


def check_placement(ours: list[dict], reach: dict[str, dict]) -> None:
    """Every reach test in one row; every case without a set of ours credited to one row, or to UNPLACED."""
    crits = [c for f in FAMILIES for c in (*f.main, *f.appendix)]
    used = [t.name for c in crits for t in c.tests]
    assert len(used) == len(set(used)) and set(used) == set(reach), (set(used) ^ set(reach))
    seen: dict[str, str] = {}
    for c in crits:
        for r in credited(c, ours):
            assert r["status"] == nums.NONE and r["id"] not in seen, (c.name, r["id"], seen.get(r["id"]))
            seen[r["id"]] = c.name
    rest = {r["solution"] for r in ours if r["status"] == nums.NONE and r["id"] not in seen}
    assert rest <= set(UNPLACED), (rest - set(UNPLACED))  # some may have left: decided in version 2.0


def main() -> None:
    rows = list(csv.DictReader(io.StringIO(nums.baseline_text("instances.csv"))))
    known, in_rows = appendix.declared(rows=False), appendix.declared(rows=True)
    reach = reach_rows()
    nums.BUILD.mkdir(exist_ok=True)
    overview(rows, reach, known, in_rows)  # the old overview table: only its checks still run (C6)
    # Table 5 (the known results with their Lean names) is dropped from the paper (structure review St11): not written any more.
    ours = nums.split(rows).ours  # among the cases open in version 2.0
    check_placement(ours, reach)
    labels = paper_labels()
    (nums.BUILD / "reach.tex").write_text(reach_table_all(ours, rows, reach, known, in_rows, labels), encoding="utf-8",
                                          newline="\n")
    (nums.BUILD / "families.tex").write_text(families_table(labels), encoding="utf-8", newline="\n")
    print(len(CRITERIA), "criteria;", len(KNOWN), "known results;",
          sum(len(f.main) + len(f.appendix) for f in FAMILIES) + sum(map(len, EXTRA_MAIN.values())) + len(SEARCH_ROWS)
          + len(CONSTRUCTION_ROWS), "rows in the reach table")


if __name__ == "__main__":
    main()
