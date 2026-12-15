"""P2's data release on Zenodo: a history-free snapshot of the repository, and the package built from it.

  release.py snapshot <base> <overlay>      prints a new commit: <base>'s files, with OVERLAY's folders from <overlay>
  release.py build <ref> <out> <date> [--local]
      writes <out>/upload (README.md, CHANGELOG.md, cases.csv, the zip), <out>/unpacked (the zip's files) and <out>/checks.txt;
      --local reads this folder's inputs from the working copy instead of <ref> (for drafts only)

The package holds every case of the La Jolla repository that our Lean library settles (the census rows with a theorem)
and the sets beyond it (BeyondSets). Standard library only; run from inside the repository.
"""
from __future__ import annotations

import csv
import hashlib
import io
import json
import os
import re
import shutil
import string
import subprocess
import sys
import tarfile
import tempfile
import zipfile
from collections import Counter, defaultdict
from dataclasses import dataclass
from enum import StrEnum
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROBLEM = "problems/signed-difference-sets"
ZENODO = f"{PROBLEM}/papers/P2/zenodo"
OVERLAY = (f"{PROBLEM}/objects", ZENODO, f"{PROBLEM}/lean/SignedDifferenceSets/JohnsonSets/NOTICE.md")
ROOT_FILES = ("lean-toolchain", "lake-manifest.json", "LICENSE", "LICENSE-CC-BY-4.0.txt")
INPUTS = (f"{PROBLEM}/lean", f"{PROBLEM}/objects", f"{PROBLEM}/papers/P2/data", ZENODO) + ROOT_FILES
LIB = "SignedDifferenceSets"
LEAN_DIR = "lean"  # the library's folder in the package, as in the repository
PACKAGE = "sds-data"
VERSION = "1.1"
ZIP_NAME = f"signed-difference-sets-lean-v{VERSION}.zip"
BASE_TAG = "signed-difference-sets/P2-v1"
SNAPSHOT_TAG = "signed-difference-sets/data-v1.1"
DOI = "10.5281/zenodo.24943140"
REPO_CASES = "70,543"
KEY = re.compile(r"SDS\((\d+),(-?\d+),(-?\d+),\[([\d,]+)\]\)")
INTERNAL_ID = re.compile(r"\b[NZCREIFO]\d+\b")
BEYOND_NOTE = "not in the La Jolla repository"
CSV_COLUMNS = ["gordon_key", "v", "k", "lambda", "n", "group", "answer", "lean_theorem", "set_file", "method_family",
               "method", "first_public", "first_public_date", "note"]
FREE_TEXT = ("method_family", "method", "first_public", "note")  # columns that must not carry internal IDs
LAKEFILE = f"""name = "{PACKAGE}"
version = "{VERSION}.0"
defaultTargets = ["{LIB}"]

[leanOptions]
pp.unicode.fun = true
autoImplicit = false
relaxedAutoImplicit = false
weak.linter.mathlibStandardSet = true
maxSynthPendingDepth = 3

[[require]]
name = "mathlib"
scope = "leanprover-community"
rev = "v4.35.0"

[[lean_lib]]
name = "{LIB}"
srcDir = "{LEAN_DIR}"
"""


class Answer(StrEnum):
    EXISTS = "exists"
    NONE = "none"


class Src(StrEnum):
    """The census's first-public sources (census.py `Src`)."""
    OURS = "ours"
    PAPER = "this-paper"
    GOKANAKONDA = "gokanakonda"
    JOHNSON = "johnson"
    MASSELOT = "masselot"
    FOURNDRXXS = "4ndrxxs"
    LITERATURE = "literature"
    GORDON_V2 = "gordon-v2.0"
    PROOFXIV_A = "proofxiv-a"
    PROOFXIV_B = "proofxiv-b"


OUR_REPO = "Schneider, github.com/qedavid/solverz"
OURS_FIRST_ON_TIE = {Src.GORDON_V2, Src.PROOFXIV_A, Src.JOHNSON, Src.FOURNDRXXS}  # census TIE_ORDER, but:
# ProofXiv B's page dates its version 1 at 2026-11-19 00:23 UTC, before our push that day (02:16 UTC); the user,
# 2026-12-05: on that day it comes first. Its claims are in the census's column `claims`.
CLAIM_FIRST = {Src.PROOFXIV_B: "2026-11-19"}
THIS_DATASET = "this dataset"
CITATION = {
    Src.GOKANAKONDA: "Gokanakonda, Zenodo 10.5281/zenodo.22741543",
    Src.MASSELOT: "Masselot, Zenodo 10.5281/zenodo.21901580",
    Src.FOURNDRXXS: "4ndrxxs, github.com/4ndrxxs/signed-difference-set-cofactors",
    Src.GORDON_V2: "Gordon, La Jolla Signed Difference Set Repository, commit 0363d5b",
    Src.PROOFXIV_A: "ProofXiv, proofxiv.org/papers/3cd746a4-57e0-473a-942c-477399181a53",
    Src.PROOFXIV_B: "ProofXiv, proofxiv.org/papers/d2f7c98f-11cd-4839-ba80-4ddb8d9e84f9",
}
JOHNSON_BY_DATE = {"2026-11-25": "Johnson, Zenodo 10.5281/zenodo.24543368 (v1.0)",
                   "2026-11-29": "Johnson, Zenodo 10.5281/zenodo.24643024 (v1.1)",
                   "2026-12-04": "Johnson, Zenodo 10.5281/zenodo.24842630 (v1.2)"}
FMX_YEAR = "2016"
LITERATURE_BY_YEAR = {  # census.py LITERATURE_YEAR and literature.tsv
    FMX_YEAR: "Feng, Momihara, Xiang, J. Algebraic Combin. 43 (2016), doi:10.1007/s10801-016-0664-z",
    "2023": "Gordon, Des. Codes Cryptogr. 91 (2023), doi:10.1007/s10623-022-01171-8",
    "2024": "He, Chen, Ge, Des. Codes Cryptogr. 92 (2024), doi:10.1007/s10623-024-01389-8",
    "1994": "Delsarte, Goethals, Seidel, Canad. J. Math. 23 (1971), with Arasu, Jungnickel, Ma, Pott, "
            "J. Combin. Theory Ser. A 67 (1994), doi:10.1016/0097-3165(94)90007-8",
}
# the reference list's keys (surnames, year) of each first_public citation
FP_REFS = {
    CITATION[Src.GOKANAKONDA]: [(("Gokanakonda",), "2026")], CITATION[Src.MASSELOT]: [(("Masselot",), "2026")],
    CITATION[Src.FOURNDRXXS]: [(("4ndrxxs",), "2026")], CITATION[Src.GORDON_V2]: [(("Gordon",), "2026")],
    CITATION[Src.PROOFXIV_A]: [(("ProofXiv",), "2026a")], CITATION[Src.PROOFXIV_B]: [(("ProofXiv",), "2026b")],
    **{c: [(("Johnson",), "2026")] for c in JOHNSON_BY_DATE.values()},
    LITERATURE_BY_YEAR[FMX_YEAR]: [(("Feng", "Momihara", "Xiang"), "2016")],
    LITERATURE_BY_YEAR["2023"]: [(("Gordon",), "2023")], LITERATURE_BY_YEAR["2024"]: [(("He", "Chen", "Ge"), "2024")],
    LITERATURE_BY_YEAR["1994"]: [(("Delsarte", "Goethals", "Seidel"), "1971"),
                                 (("Arasu", "Jungnickel", "Ma", "Pott"), "1994")],
}
OURS_CITE = "Schneider, in preparation"
OURS_REF = (("Schneider",), "in preparation")
AUTHOR_YEAR = re.compile(r"((?:[A-Z][\w'’-]+|4ndrxxs)(?:(?:, | and )[A-Z][\w'’-]+)*) (\d{4}[ab]?)\b")
REF_ENTRY = re.compile(r"^- (.+?) \((\d{4}[ab]?|in preparation)\)\.", re.M)
INITIALS = re.compile(r"(?:[A-Z]\.\s?)+")


def ref_key(names: str, year: str) -> tuple[tuple[str, ...], str]:
    parts = [x.strip() for x in names.replace(" and ", ", ").split(",") if x.strip()]
    return tuple(x for x in parts if not INITIALS.fullmatch(x)), year


SET_CODE = "sets"  # methods.tsv's code for an explicit set
V10_METHODS = "methods-v1.0.tsv"  # gordon_key -> the method code v1.0 gave a `none` case that has no sieve criterion
CHANGELOG = "CHANGELOG.md"  # a template like the README's
MONTHS = ("January", "February", "March", "April", "May", "June", "July", "August", "September", "October",
          "November", "December")
JOHNSON_PREFIX = f"{LIB}.JohnsonSets."
STATEMENT = f"{LIB}.Statement"
TESTS = f"{LIB}.Tests."
ROOT_DOC = """
/-!
# Signed difference sets: the data release's library

The root of this release: it imports the modules that declare the theorems of `cases.csv`, the definitions in
`SignedDifferenceSets.Statement`, everything they import, and the tests of these modules; `lake build` checks them.
-/
"""
BEYOND_PREFIX = "BeyondSets."


# --- git

TOP = subprocess.run(["git", "rev-parse", "--show-toplevel"], capture_output=True, text=True, check=True,
                     cwd=HERE).stdout.strip()  # paths are the repository's, wherever this runs from


def git(*args: str, env: dict | None = None, input: str | None = None) -> str:
    return subprocess.run(["git", *args], capture_output=True, text=True, encoding="utf-8", check=True, env=env,
                          input=input, cwd=TOP).stdout


def gitb(*args: str, env: dict | None = None, input: bytes | None = None) -> bytes:
    """Bytes in and out: no newline translation, for NUL-separated plumbing."""
    return subprocess.run(["git", *args], capture_output=True, check=True, env=env, input=input, cwd=TOP).stdout


def snapshot(base: str, overlay: str) -> None:
    base_c, over_c = git("rev-parse", f"{base}^{{commit}}").strip(), git("rev-parse", f"{overlay}^{{commit}}").strip()
    with tempfile.TemporaryDirectory() as d:
        env = dict(os.environ, GIT_INDEX_FILE=str(Path(d) / "index"))
        git("read-tree", base_c, env=env)
        for p in OVERLAY:
            gitb("update-index", "--force-remove", "-z", "--stdin", env=env, input=gitb("ls-files", "-z", "--", p, env=env))
            gitb("update-index", "-z", "--index-info", env=env, input=gitb("ls-tree", "-r", "-z", over_c, "--", p))
        tree = git("write-tree", env=env).strip()
    msg = (f"Snapshot for P2's data release v{VERSION}\n\nThe files of {base} ({base_c}), with "
           f"{', '.join(OVERLAY)} from {over_c}; no history.\n\nBase: {base_c}\nOverlay: {over_c}\n\n"
           "Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>\n")
    commit = git("commit-tree", tree, "-m", msg).strip()
    print(git("diff", "--stat", base_c, commit), end="")
    print(commit)


def extract(ref: str, dest: Path) -> None:
    present = [p for p in INPUTS if git("ls-tree", ref, "--", p).strip()]  # in --local builds the zenodo folder may be absent
    data = gitb("archive", "--format=tar", ref, "--", *present)
    with tarfile.open(fileobj=io.BytesIO(data)) as t:
        t.extractall(dest, filter="data")


# --- groups and sets

def factor(m: int) -> list[int]:
    out, p = [], 2
    while p * p <= m:
        q = 1
        while m % p == 0:
            m //= p
            q *= p
        if q > 1:
            out.append(q)
        p += 1
    return out + ([m] if m > 1 else [])


def canonical(ms: list[int]) -> list[int]:
    """The group's elementary divisors: two lists give isomorphic groups iff these agree."""
    return sorted(q for m in ms for q in factor(m))


def parse_key(key: str) -> tuple[int, int, int, list[int]]:
    v, k, lam, ms = KEY.fullmatch(key).groups()
    return int(v), int(k), int(lam), [int(m) for m in ms.split(",")]


def make_key(v: int, k: int, lam: int, ms: list[int]) -> str:
    return f"SDS({v},{k},{lam},[{','.join(map(str, ms))}])"


SET_HEAD = re.compile(r"(C\d+(?:xC\d+)*) \((\d+),(\d+),(-?\d+)\)")


def check_set(text: str) -> tuple[list[int], int, int, int, str]:
    """Reads a set file and checks the signed difference set condition directly; returns (ms, v, k, λ, problem)."""
    lines = [ln for ln in text.splitlines() if ln.strip()]
    m = SET_HEAD.fullmatch(lines[0].strip())
    if not m:
        return [], 0, 0, 0, f"bad header {lines[0]!r}"
    ms = [int(c) for c in m.group(1)[1:].split("xC")]
    v, k, lam = int(m.group(2)), int(m.group(3)), int(m.group(4))
    pts = []
    for ln in lines[1:]:
        *c, s = ln.split()
        if len(c) != len(ms) or s not in "+-":
            return ms, v, k, lam, f"bad line {ln!r}"
        pts.append((tuple(int(x) % mm for x, mm in zip(c, ms)), 1 if s == "+" else -1))
    if len(pts) != k or len({p for p, _ in pts}) != k:
        return ms, v, k, lam, f"{len(pts)} elements, k = {k}"
    corr: Counter = Counter()
    for x, a in pts:
        for y, b in pts:
            if x != y:
                corr[tuple((yy - xx) % mm for xx, yy, mm in zip(x, y, ms))] += a * b
    order = 1
    for mm in ms:
        order *= mm
    bad = [g for g, t in corr.items() if t != lam]
    missing = order - 1 - len(corr)
    if bad or (missing and lam != 0):
        return ms, v, k, lam, f"autocorrelation differs from {lam} at {len(bad)} shifts, {missing} shifts unhit"
    return ms, v, k, lam, ""


# --- Lean

NS_OPEN = re.compile(r"^namespace\s+(\S+)")
SECTION = re.compile(r"^(?:@\[[^\]]*\]\s*)?(?:(?:public|private|noncomputable)\s+)*(?:section|mutual)\b")
END = re.compile(r"^end(?:\s+(\S+))?\s*$")
DECL = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|public|noncomputable|nonrec|partial|unsafe)\s+)*"
                  r"(theorem|lemma|def|abbrev)\s+([^\s:({\[⦃]+)")
IMPORT = re.compile(r"^(?:public\s+)?(?:meta\s+)?import\s+(" + LIB + r"[\w.]*)", re.M)
FORBIDDEN = re.compile(r"\bsorry\b|\bnative_decide\b|^\s*(?:private\s+)?axiom\s", re.M)


@dataclass
class Decl:
    file: str
    kind: str
    lines: list[str]
    start: int

    def text(self, limit: int = 60) -> str:
        return "\n".join(self.lines[self.start:self.start + limit])

    def statement(self) -> str:
        t = self.text()
        i = t.find(":=")
        return t if i < 0 else t[:i]


def strip_comments(text: str) -> str:
    """Removes /- … -/ (nested) and -- comments, keeping line breaks."""
    out, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else "")
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def index_lean(files: dict[str, str]) -> dict[str, Decl]:
    decls: dict[str, Decl] = {}
    for rel, text in files.items():
        lines = strip_comments(text).split("\n")
        stack: list[str] = []
        for i, ln in enumerate(lines):
            if m := NS_OPEN.match(ln):
                stack.append(m.group(1))
            elif SECTION.match(ln):
                stack.append("")
            elif m := END.match(ln):
                if stack:
                    stack.pop()
            elif m := DECL.match(ln):
                name = ".".join([s for s in stack if s] + [m.group(2)])
                decls[name] = Decl(rel, m.group(1), lines, i)
    return decls


LIST_STMT = re.compile(r"x\s*∈\s*([\w'.]+)\s*\)")
LIST_HAS = re.compile(r"(¬\s*)?@?HasSDS\s*\(Grp\s+x(\.1)?\.ms\)\s*_\s*\w+\s+x(?:\.1)?\.k\s+x(?:\.1)?\.lam")
DIRECT_HAS = re.compile(r"(¬\s*)?@?HasSDS\s*\(([^()]*)\)\s*(?:_\s+\w+\s+)?(\d+)\s+(\(\s*-?\s*\d+\s*(?::\s*ℤ\s*)?\)|-?\d+)")
INT_LIT = re.compile(r"-?\d+")
ROW = r"⟨(\d+),\s*\[([\d,\s]*)\],\s*(\d+),\s*(-?\d+)⟩"
ROW_PLAIN = re.compile(ROW)
ROW_PAIR = re.compile(r"\(\s*" + ROW + r"\s*,")


def parse_group(g: str) -> list[int] | None:
    g = g.strip()
    if m := re.fullmatch(r"Grp\s*\[([\d,\s]*)\]", g):
        return [int(x) for x in m.group(1).split(",")]
    parts = [p.strip() for p in g.split("×")]
    if all(re.fullmatch(r"ZMod\s+\d+", p) for p in parts):
        return [int(p.split()[1]) for p in parts]
    return None


def list_rows(d: Decl) -> dict[int, tuple[list[int], int, int]] | None:
    t = "\n".join(d.lines[d.start:])
    i = t.find(":=")
    head, body = t[:i], t[i + 2:].lstrip()
    if not body.startswith("["):
        return None
    depth = 0
    for j, ch in enumerate(body):
        depth += ch == "["
        depth -= ch == "]"
        if depth == 0:
            body = body[:j + 1]
            break
    pat = ROW_PLAIN if re.search(r":\s*List\s+Row\s*$", head.strip()) else ROW_PAIR
    return {int(a): ([int(x) for x in b.split(",")], int(c), int(e)) for a, b, c, e in pat.findall(body)}


def resolve(decls: dict[str, Decl], ns: str, name: str) -> Decl | None:
    parts = ns.split(".")
    for i in range(len(parts), -1, -1):
        if (q := ".".join(parts[:i] + [name])) in decls:
            return decls[q]
    return None


def check_theorem(decls: dict[str, Decl], lists: dict, name: str, rid: int | None, ms: list[int], k: int, lam: int,
                  answer: Answer) -> str:
    """'' if the theorem states this case's answer; 'unrecognised: …' if its form is not one we read; else the problem."""
    d = decls.get(name)
    if d is None or d.kind not in ("theorem", "lemma"):
        return "not declared in the shipped modules"
    st = d.statement()
    if (m := LIST_STMT.search(st)) and (h := LIST_HAS.search(st)):
        if rid is None:
            return "a list theorem for a case without an id"
        lst = resolve(decls, name.rsplit(".", 1)[0], m.group(1))
        if lst is None:
            return f"list {m.group(1)} not found"
        if lst.file + lst.lines[lst.start] not in lists:
            lists[lst.file + lst.lines[lst.start]] = list_rows(lst)
        rows = lists[lst.file + lst.lines[lst.start]]
        if rows is None:
            return f"unrecognised: list {m.group(1)} is not a literal"
        if rid not in rows:
            return f"row {rid} not in {m.group(1)}"
        lms, lk, llam = rows[rid]
        neg = bool(h.group(1))
    elif h := DIRECT_HAS.search(st):
        lms = parse_group(h.group(2))
        if lms is None:
            return f"unrecognised: group {h.group(2)!r}"
        lk, llam = int(h.group(3)), int(INT_LIT.search(h.group(4).replace(" ", "")).group(0))
        neg = bool(h.group(1))
    else:
        return "unrecognised: statement form"
    if canonical(lms) != canonical(ms) or (lk, llam) != (k, lam):
        return f"states {lms}, k = {lk}, λ = {llam}"
    if neg != (answer == Answer.NONE):
        return "states the opposite answer"
    return ""


def decl_body(d: Decl) -> str:
    """The declaration's text up to the next top-level declaration, namespace or end."""
    end = d.start + 1
    while end < len(d.lines) and not (DECL.match(d.lines[end]) or NS_OPEN.match(d.lines[end]) or END.match(d.lines[end])):
        end += 1
    return "\n".join(d.lines[d.start:end])


def lean_set(decls: dict[str, Decl], theorem: str) -> tuple[list[int], list[int]] | str:
    """The set a `hasSDS` theorem checks, as (the group's factors in Lean's order, the sign of each element in
    first-coordinate-outermost order); a string if its encoding is not one we read."""
    ns = theorem.rsplit(".", 1)[0]
    d = decls.get(f"{ns}.sds")
    if d is None:
        return "no sds"
    st = d.statement()
    ms = parse_group(st.split(":", 1)[1].rsplit("→", 1)[0])
    if ms is None:
        return f"group {st!r}"
    body = decl_body(d).split(":=", 1)[1]
    if "ofMasks" in body:
        masks = []
        for part in ("plus", "minus"):
            p = decls.get(f"{ns}.{part}")
            if p is None:
                return f"no {part}"
            masks.append(int(re.search(r"0x[0-9a-fA-F]+|\d+", decl_body(p).split(":=", 1)[1]).group(0), 0))  # one line
        size = 1
        for m in ms:
            size *= m
        return ms, [1 if masks[0] >> i & 1 else -1 if masks[1] >> i & 1 else 0 for i in range(size)]
    if "![" in body:
        lit, depth = body[body.index("!["):], 0
        for j, ch in enumerate(lit):  # the literal ends at its closing bracket; `p.1 p.2` follows
            depth += (ch == "[") - (ch == "]")
            if depth == 0 and ch == "]":
                lit = lit[:j + 1]
                break
        return ms, [int(x) for x in INT_LIT.findall(lit)]
    return "encoding"


def file_word(text: str) -> tuple[list[int], list[int]]:
    lines = [ln for ln in text.splitlines() if ln.strip()]
    ms = [int(c) for c in SET_HEAD.fullmatch(lines[0].strip()).group(1)[1:].split("xC")]
    size = 1
    for m in ms:
        size *= m
    word = [0] * size
    for ln in lines[1:]:
        *c, s = ln.split()
        i = 0
        for x, m in zip(c, ms):
            i = i * m + int(x)
        word[i] = 1 if s == "+" else -1
    return ms, word


def closure_of(seeds: set[str], imports: dict[str, list[str]]) -> set[str]:
    seen, stack = set(), list(seeds)
    while stack:
        m = stack.pop()
        if m not in seen:
            seen.add(m)
            stack.extend(imports[m])
    return seen


def closure(lean: Path) -> list[str]:
    seen, stack = set(), [LIB]
    while stack:
        m = stack.pop()
        if m in seen:
            continue
        seen.add(m)
        stack.extend(IMPORT.findall((lean / (m.replace(".", "/") + ".lean")).read_text(encoding="utf-8")))
    return sorted(seen)


# --- inputs

def read_tsv(path: Path) -> list[dict]:
    with open(path, encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def objects_index_text(text: str) -> list[list[str]]:
    return [[c.strip() for c in ln.split("|")[1:-1]] for ln in text.splitlines() if ln.startswith("| O")]


def objects_index(path: Path) -> list[list[str]]:
    return objects_index_text(path.read_text(encoding="utf-8"))


# --- build

def build(ref: str, out: Path, date: str, local: bool) -> int:
    fails: list[str] = []
    warns: list[str] = []
    commit = git("rev-parse", f"{ref}^{{commit}}").strip()
    msg = git("log", "-1", "--format=%B", commit)
    base = m.group(1) if (m := re.search(r"^Base: (\w+)$", msg, re.M)) else commit
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp)
        extract(commit, src)
        prob = src / PROBLEM
        zen = HERE if local else src / ZENODO
        cases = read_tsv(prob / "papers/P2/data/cases.tsv")
        fmx_ids = {r["id"] for r in read_tsv(prob / "papers/P2/data/census/literature.tsv") if r["source"] == "fmx"}
        methods = {r["code"]: r for r in read_tsv(zen / "methods.tsv")}
        v10_methods = {r["gordon_key"]: r["code"] for r in read_tsv(zen / V10_METHODS)}
        no_criterion: set[str] = set()  # the `none` cases without a sieve criterion: exactly v10_methods' keys
        ours = {r["key"]: r for r in read_tsv(zen / "our-records.tsv")}  # ours.py
        objs = objects_index(prob / "objects/_objects.md")

        # the Lean library: the root's import closure, with the notices of its folders
        lean = prob / "lean"
        mods = closure(lean)
        files = {m.replace(".", "/") + ".lean": (lean / (m.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
                 for m in mods}
        decls = index_lean(files)
        for rel, text in files.items():
            for f in FORBIDDEN.finditer(strip_comments(text)):
                fails.append(f"forbidden `{f.group(0).strip()}` in {rel}")
        for rel, text in files.items():  # every Row structure must be ⟨id, ms, k, lam⟩, as the list check reads it
            for s in re.finditer(r"^structure Row where\n((?:\s+\w+ : .*\n)+)", strip_comments(text), re.M):
                fields = re.findall(r"^\s+(\w+) :", s.group(1), re.M)
                if "ms" in fields and fields[:4] != ["id", "ms", "k", "lam"]:
                    fails.append(f"Row in {rel} has fields {fields}")

        # the sets: case id -> its object files (the index's Instance column)
        by_case: dict[str, list[list[str]]] = defaultdict(list)
        for o in objs:
            for n in re.findall(r"N\d+", o[3]):
                by_case[n].append(o)

        rows: list[dict] = []
        set_files: dict[str, str] = {}
        lists: dict = {}
        unrecognised: Counter = Counter()

        def credit(r: dict, key: str) -> tuple[str, str]:
            """The earlier of the census's first public record and ours (our-records.tsv); on the same day, the
            census's order (ours before the sources in OURS_FIRST_ON_TIE)."""
            src_ = r["first_public"]
            mine = ours[key]["date"] if key in ours else ""
            if src_ in (Src.OURS, Src.PAPER, ""):
                dates = [d for d in (r["first_public_date"] if src_ == Src.OURS else "", mine) if d]
                if not dates:
                    return THIS_DATASET, date
                for c in r.get("claims", "").split(";"):
                    s, _, rest = c.partition(":")
                    if s in CLAIM_FIRST and rest.split(":")[0] == r["status"] and CLAIM_FIRST[s] <= min(dates):
                        return CITATION[Src(s)], CLAIM_FIRST[s]
                return OUR_REPO, min(dates)
            cite, when = others(r, key, src_)
            if mine and (mine < when or (mine == when and src_ in OURS_FIRST_ON_TIE)):
                return OUR_REPO, mine
            return cite, when

        def others(r: dict, key: str, src_: str) -> tuple[str, str]:
            if src_ == Src.JOHNSON:
                if r["first_public_date"] not in JOHNSON_BY_DATE:
                    fails.append(f"{key}: Johnson date {r['first_public_date']}")
                return JOHNSON_BY_DATE.get(r["first_public_date"], ""), r["first_public_date"]
            if src_ == Src.LITERATURE:
                y = r["first_public_date"]
                if y not in LITERATURE_BY_YEAR or (y == FMX_YEAR) != (r["id"] in fmx_ids):
                    fails.append(f"{key}: literature year {y}")
                return LITERATURE_BY_YEAR.get(y, ""), y
            if src_ in CITATION:
                return CITATION[Src(src_)], r["first_public_date"]
            fails.append(f"{key}: unknown first public {src_!r}")
            return "", ""

        def method(code: str, key: str) -> tuple[str, str]:
            if not code:
                return "", ""
            if code not in methods:
                fails.append(f"{key}: method code {code} not in methods.tsv")
                return "", ""
            return methods[code]["family"], methods[code]["name"]

        set_vs_lean: Counter = Counter()

        def add_set(key: str, ofile: str, ms: list[int], v: int, k: int, lam: int, theorem: str) -> str:
            text = (prob / "objects" / ofile).read_text(encoding="utf-8")
            sms, sv, sk, slam, problem = check_set(text)
            if problem:
                fails.append(f"{key}: set {ofile}: {problem}")
            if canonical(sms) != canonical(ms) or (sv, sk, slam) != (v, k, lam):
                fails.append(f"{key}: set {ofile} is {sms} ({sv},{sk},{slam})")
            ls = lean_set(decls, theorem)
            if isinstance(ls, str):
                set_vs_lean[f"not read: {ls}"] += 1
                warns.append(f"{key}: the set of {theorem} is not read ({ls})")
            elif ls[0] != sms:
                set_vs_lean["Lean orders the factors differently"] += 1
                warns.append(f"{key}: {theorem} is on {ls[0]}, the file on {sms}")
            elif ls[1] != file_word(text)[1]:
                set_vs_lean["differs"] += 1
                fails.append(f"{key}: set {ofile} differs from the set {theorem} checks")
            else:
                set_vs_lean["equal"] += 1
            name = f"sets/{key}.txt"
            if name in set_files:
                fails.append(f"{key}: two sets")
            set_files[name] = text
            return name

        for r in cases:
            if not (r["lean"] and r["solution"]):  # the cases P2 counts as settled here: our Solutions
                continue
            key = r["key"]
            if r["lean"].startswith(JOHNSON_PREFIX):
                fails.append(f"{key}: a Solution proved by Johnson's set {r['lean']}")
            v, k, lam, ms = parse_key(key)
            answer = Answer(r["status"])
            problem = check_theorem(decls, lists, r["lean"], int(r["id"][1:]), ms, k, lam, answer)
            if problem.startswith("unrecognised"):
                unrecognised[problem] += 1
            elif problem:
                fails.append(f"{key}: {r['lean']}: {problem}")
            set_file = ""
            code = r["sieve_criterion"]
            if answer == Answer.NONE and not code:
                no_criterion.add(key)
                code = v10_methods.get(key, "")
            if answer == Answer.EXISTS:
                code = code or SET_CODE
                if not r["lean"].startswith(JOHNSON_PREFIX):
                    os_ = by_case.get(r["id"], [])
                    if len(os_) != 1:
                        fails.append(f"{key}: {len(os_)} object files")
                    else:
                        o = os_[0]  # its tie to the theorem is checked element by element in add_set
                        set_file = add_set(key, o[1].split("](")[1].rstrip(")"), ms, v, k, lam, r["lean"])
            fam, meth = method(code, key)
            if not meth:
                fails.append(f"{key}: no method")
            fp, fpd = credit(r, key)
            rows.append(dict(gordon_key=key, v=v, k=k, **{"lambda": lam}, n=k - lam, group=" x ".join(f"Z{m}" for m in ms),
                             answer=answer, lean_theorem=r["lean"], set_file=set_file, method_family=fam, method=meth,
                             first_public=fp, first_public_date=fpd, note=""))

        for k_ in sorted(no_criterion ^ set(v10_methods)):
            fails.append(f"{V10_METHODS}: {k_} {'missing' if k_ in no_criterion else 'has a sieve criterion or is no none row'}")

        keys = {r["key"] for r in cases}
        for o in objs:  # the sets beyond the repository
            if not o[6].strip("`").startswith(BEYOND_PREFIX):
                continue
            ofile = o[1].split("](")[1].rstrip(")")
            head = (prob / "objects" / ofile).read_text(encoding="utf-8").splitlines()[0]
            hm = SET_HEAD.fullmatch(head.strip())
            ms = [int(c) for c in hm.group(1)[1:].split("xC")]
            v, k, lam = int(hm.group(2)), int(hm.group(3)), int(hm.group(4))
            key = make_key(v, k, lam, ms)
            if key in keys:
                fails.append(f"{key}: a beyond set is in the repository")
            lean_name = f"{LIB}.{o[6].strip('`')}"
            problem = check_theorem(decls, lists, lean_name, None, ms, k, lam, Answer.EXISTS)
            if problem:
                fails.append(f"{key}: {lean_name}: {problem}")
            fam, meth = method(SET_CODE, key)
            fp, fpd = credit({"first_public": Src.PAPER, "first_public_date": "", "id": ""}, key)
            rows.append(dict(gordon_key="", v=v, k=k, **{"lambda": lam}, n=k - lam, group=" x ".join(f"Z{m}" for m in ms),
                             answer=Answer.EXISTS, lean_theorem=lean_name, set_file=add_set(key, ofile, ms, v, k, lam, lean_name),
                             method_family=fam, method=meth, first_public=fp, first_public_date=fpd, note=BEYOND_NOTE))

        for code, mrow in methods.items():
            if not mrow["name"]:
                warns.append(f"methods.tsv: {code} has no name")
            if not mrow["credit"]:
                warns.append(f"methods.tsv: {code} has no credit")
        for r in rows:
            for c in FREE_TEXT:
                if INTERNAL_ID.search(str(r[c])):
                    fails.append(f"{r['gordon_key'] or r['set_file']}: internal ID in {c}: {r[c]!r}")
        row_keys = {r["gordon_key"] for r in rows} | {r["set_file"][5:-4] for r in rows if r["set_file"]}
        for k_ in ours:
            if k_ not in row_keys:
                fails.append(f"our-records.tsv: {k_} is no row")

        # counts
        in_repo = [r for r in rows if r["gordon_key"]]
        n = dict(total=len(in_repo), none=sum(r["answer"] == Answer.NONE for r in in_repo),
                 exists=sum(r["answer"] == Answer.EXISTS for r in in_repo),
                 johnson=sum(r["lean_theorem"].startswith(JOHNSON_PREFIX) for r in in_repo),
                 beyond=len(rows) - len(in_repo))
        n["sets"] = n["exists"] + n["beyond"]
        if n["none"] + n["exists"] != n["total"]:
            fails.append(f"counts: {n['none']} + {n['exists']} != {n['total']}")
        fp_counts = Counter(r["first_public"] for r in in_repo)

        # the shipped Lean: the modules that declare the rows' theorems, the statement, their imports, and the tests
        # that import nothing else; a root that imports them. A part of the library closed under imports compiles
        # because the whole did: Lean builds each module from its imports only.
        imports = {m: IMPORT.findall(files[m.replace(".", "/") + ".lean"]) for m in mods}
        seeds = {STATEMENT} | {decls[r["lean_theorem"]].file[:-5].replace("/", ".") for r in rows}
        need = closure_of(seeds, imports)
        root_imports = imports[LIB]
        tests = {m for m in root_imports if m.startswith(TESTS) and closure_of({m}, imports) - {m} <= need}
        shipped = need | tests
        direct = [m for m in root_imports if m in shipped] + sorted(shipped - set(root_imports))  # every shipped module
        root_text = "module\n\n" + "".join(f"public import {m}\n" for m in direct) + ROOT_DOC
        if closure_of(set(direct), imports) != shipped:
            fails.append("the release root's import closure differs from the shipped modules")
        files = {rel: text for rel, text in files.items() if rel[:-5].replace("/", ".") in shipped}
        files[LIB + ".lean"] = root_text
        dropped = sorted(set(mods) - shipped - {LIB})
        mods = sorted(shipped | {LIB})

        # the package
        if out.exists():  # empty it in place: a folder may be open elsewhere (Windows), so folders stay
            for p in sorted(out.rglob("*"), key=lambda x: len(x.parts), reverse=True):
                if p.is_file():
                    p.unlink()
                else:
                    try:
                        p.rmdir()
                    except OSError:
                        pass
        up, unp = out / "upload", out / "unpacked"
        up.mkdir(parents=True, exist_ok=True)
        for rel, text in files.items():
            (unp / LEAN_DIR / rel).parent.mkdir(parents=True, exist_ok=True)
            (unp / LEAN_DIR / rel).write_text(text, encoding="utf-8", newline="\n")
        lean_dirs = {str(Path(rel).parent).replace("\\", "/") for rel in files}
        for p in lean.rglob("*"):
            rel = p.relative_to(lean).as_posix()
            if p.is_file() and p.suffix != ".lean" and str(Path(rel).parent).replace("\\", "/") in lean_dirs:
                shutil.copy2(p, unp / LEAN_DIR / rel)
                warns.append(f"copied notice {rel}")
        for name, text in set_files.items():
            (unp / name).parent.mkdir(parents=True, exist_ok=True)
            (unp / name).write_text(text, encoding="utf-8", newline="\n")
        for f in ROOT_FILES:
            shutil.copy2(src / f, unp / f)
        man = json.loads((unp / "lake-manifest.json").read_text(encoding="utf-8"))
        man["name"] = PACKAGE
        (unp / "lake-manifest.json").write_text(json.dumps(man, indent=1, ensure_ascii=False) + "\n", encoding="utf-8",
                                                newline="\n")
        (unp / "lakefile.toml").write_text(LAKEFILE, encoding="utf-8", newline="\n")
        shutil.copy2(zen / "NOTICE.md", unp / "NOTICE.md")

        with open(up / "cases.csv", "w", encoding="utf-8", newline="") as f:
            w = csv.DictWriter(f, CSV_COLUMNS, lineterminator="\n")
            w.writeheader()
            w.writerows(rows)

        used = Counter(r["method"] for r in rows if r["method"])
        key_rows = ["| Family | Method | Cases | Credit |", "|---|---|---|---|"]
        cited: set = set()  # reference keys the credits and the first_public column cite
        for code, mrow in methods.items():
            c = sum(1 for r in rows if r["method"] == mrow["name"] and r["method_family"] == mrow["family"])
            if c:
                cells = [mrow[f].replace("|", r"\|") for f in ("family", "name", "credit")]  # "p | n" inside a cell
                key_rows.append(f"| {cells[0]} | {cells[1]} | {c:,} | {cells[2]} |")
                cited |= {ref_key(nm, y) for nm, y in AUTHOR_YEAR.findall(mrow["credit"])}
                if OURS_CITE in mrow["credit"]:
                    cited.add(OURS_REF)
        for fp in {r["first_public"] for r in rows} - {OUR_REPO, THIS_DATASET}:
            if fp not in FP_REFS:
                fails.append(f"first_public {fp!r} has no reference")
            cited |= set(FP_REFS.get(fp, []))
        fp_rows = ["| First published by | Cases |", "|---|---|"] + [f"| {s} | {c:,} |" for s, c in fp_counts.most_common()
                                                                 if s not in (OUR_REPO, THIS_DATASET)]  # others only
        year = date[:4]
        values = dict(version=VERSION, date=date, year=year, doi=DOI, repo_cases=REPO_CASES, zip_name=ZIP_NAME,
                      date_long=f"{int(date[8:10])} {MONTHS[int(date[5:7]) - 1]} {year}",
                      n_total=f"{n['total']:,}", n_none=f"{n['none']:,}", n_exists=f"{n['exists']:,}",
                      n_johnson=f"{n['johnson']:,}", n_beyond=f"{n['beyond']:,}", n_sets=f"{n['sets']:,}",
                      n_ours=f"{fp_counts[OUR_REPO] + fp_counts[THIS_DATASET]:,}", n_modules=f"{len(mods):,}",
                      first_public_table="\n".join(fp_rows), method_key="\n".join(key_rows),
                      ours_sentence="The other cases were first public in this project's repository (github.com/qedavid/solverz)"
                      + (" or are first public here." if fp_counts[THIS_DATASET] else "."),
                      snapshot_tag=SNAPSHOT_TAG, snapshot_commit=commit[:12], base_commit=base[:12], base_tag=BASE_TAG)
        readme = string.Template((zen / "README.template.md").read_text(encoding="utf-8")).substitute(values)
        changelog = string.Template((zen / CHANGELOG).read_text(encoding="utf-8")).substitute(values)
        for doc, text in (("README", readme), (CHANGELOG, changelog)):
            for ln in re.sub(r"```.*?```", "", text, flags=re.S).splitlines():  # code may name modules
                if INTERNAL_ID.search(re.sub(r"`[^`]*`", "", ln)):
                    fails.append(f"{doc}: internal ID in {ln!r}")
        for d_ in (up, unp):
            (d_ / CHANGELOG).write_text(changelog, encoding="utf-8", newline="\n")
        refs = {ref_key(nm, y) for nm, y in REF_ENTRY.findall(readme)}
        for k_ in sorted(cited - refs):
            fails.append(f"README: cited but not in the references: {k_}")
        for k_ in sorted(refs - cited):
            fails.append(f"README: in the references but not cited: {k_}")
        (up / "README.md").write_text(readme, encoding="utf-8", newline="\n")
        (unp / "README.md").write_text(readme, encoding="utf-8", newline="\n")
        shutil.copy2(up / "cases.csv", unp / "cases.csv")

        stamp = (int(year), int(date[5:7]), int(date[8:10]), 0, 0, 0)
        with zipfile.ZipFile(up / ZIP_NAME, "w", zipfile.ZIP_DEFLATED, compresslevel=9) as z:
            for p in sorted(unp.rglob("*")):
                if p.is_file():
                    info = zipfile.ZipInfo(p.relative_to(unp).as_posix(), stamp)
                    info.compress_type = zipfile.ZIP_DEFLATED
                    info.external_attr = 0o644 << 16
                    z.writestr(info, p.read_bytes())

        report = [f"source {ref} = {commit}, base {base}",
                  f"modules shipped {len(mods):,} (with the generated root), of the library's {len(mods) + len(dropped):,};"
                  f" {sum(m.startswith(JOHNSON_PREFIX) for m in dropped)} of Johnson's dropped;"
                  f" declarations indexed {len(decls):,}",
                  f"rows {len(rows):,}: {n}", f"first public: {dict(fp_counts)}", f"methods used: {len(used)}",
                  f"set files {len(set_files)}; against the Lean set: {dict(set_vs_lean)}",
                  f"references: {len(refs)} listed, {len(cited)} cited", "", "theorem statements not read by the check:"]
        report += [f"  {c:6,} {p}" for p, c in unrecognised.most_common()]
        report += ["", f"FAILURES {len(fails)}"] + [f"  {x}" for x in fails[:300]]
        report += ["", f"WARNINGS {len(warns)}"] + [f"  {x}" for x in warns[:300]]
        report += ["", "sha256"] + [f"  {hashlib.sha256(p.read_bytes()).hexdigest()}  {p.name}" for p in sorted(up.iterdir())]
        (out / "checks.txt").write_text("\n".join(report) + "\n", encoding="utf-8", newline="\n")
        print("\n".join(report[:12 + len(unrecognised)]))
        print(f"FAILURES {len(fails)}, WARNINGS {len(warns)}; see {out / 'checks.txt'}")
        return 1 if fails else 0


def main() -> None:
    a = sys.argv[1:]
    if a[:1] == ["snapshot"] and len(a) == 3:
        snapshot(a[1], a[2])
    elif a[:1] == ["build"] and len(a) in (4, 5):
        sys.exit(build(a[1], Path(a[2]), a[3], a[4:] == ["--local"]))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main()
