"""Audit 1a: trace each exhaustive search record to the output that shows it complete. Used by searches.py.

A record keeps the kind `exhaustive` only if an output file shows, for that row: the search finished with `none`
(no cut, cap or time limit), in exact arithmetic (or re-done exactly on that row), by an engine validated against
known sets or brute force; the reviews named below hold the validation. Otherwise it becomes `no-proof`, and the
reason is recorded. Sources: the committed reviews (reviews/R<n>/), the worktree's scratch/e10.out, e11.out, and the
experiment E32 (brief 5's Lat5 runs, no Review; its validation runs are in E32), and E34 (the float-enumerated
lists of the structure and join records recomputed exactly: a case whose lists all have their recorded size is traced).
"""
import csv
import os
import re

import common as c

REVIEWS = os.path.join(c.PROB, "reviews")
SEARCH5 = os.path.join(c.PROB, "experiments", "E32", "out")  # brief 5 (Lat5), recorded as E32
SEARCH5_FILES = ("main_A.tsv", "main_B.tsv", "retry_A.tsv", "nosym.tsv")
E34 = os.path.join(c.PROB, "experiments", "E34", "compare.tsv")  # the float lists recomputed exactly (2026-12-01)
E10_FILES = (os.path.join(c.PROB, "scratch", "e10.out"), os.path.join(c.PROB, "scratch", "e11.out"))
NONE = "none"

# Why a record is not traced
NT_FLOAT_LISTS = "lists built by floating-point enumeration, not redone exactly on this row"
NT_JOIN_FLOAT = "join.py's value lists use a floating-point Fincke-Pohst; R53's exact engine did not decide this row"
NT_STRUCT_CUT = "R58's independent join was cut at 600 s on this row; only the same code reproduced it"
NT_O3_ONE = "R61: one engine only (UNCLEAR)"
NT_FLOAT_TEST = "the check's character test is in floating point (tolerance 1e-6 n)"
NT_MILP = "the check is a HiGHS integer program (floating point)"
NT_NO_OUTPUT = "no output line found for this row"

# Reviews whose per-row result is a table line or a sentence (file, regex that must match).
MD_EVIDENCE = {
    "I24": {i: ("R63.md", r"^\| [^|]*" + i + r"\b[^|]*\|.*\| KILL") for i in
            ("N341", "N1824", "N6058", "N6059", "N16721", "N20958")},
    "F1": {"N44187": ("R65.md", r"^\| N44187 \| s_A > k_A")},
    "F3": {"N9050": ("R62.md", r"N9050\*\*, cut in F3's second formulation, is now exact `none`"),
           "N38249": ("R64.md", r"^\| N38249 \| hand proof plus `b38249.py`")},
    "transfer-a": {"N3806": ("R68.md", r"^\| N3806 .*NO-IMAGE, complete.*\| `none` \|"),
                   "N10153": ("R71.md", r"^\| N10153 "), "N33149": ("R71.md", r"^\| N33149 ")},
    "F2": {"N11627": ("R59.md", r"With N11627 by hand")},
}


def _tsv(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        return list(csv.DictReader(f, delimiter="\t"))


def _lines(path):
    with open(path, encoding="utf-8", errors="replace") as f:
        return f.read().splitlines()


class Tracer:
    def __init__(self):
        R = os.path.join
        self.join = {}  # a row can have several lines (with and without Thm 3.4); a `none` line wins
        for r in _tsv(R(REVIEWS, "R53", "checked.tsv")):
            if not self.join.get(r["id"], "").startswith(NONE):
                self.join[r["id"]] = r["my_verdict"]
        self.ant = {r["id"] for r in _tsv(R(REVIEWS, "R54", "checked.tsv"))
                    if r["kind"] == "row" and r["verdict"] == "EQUAL" and r["mine (exact)"].startswith(NONE)}
        self.lat5 = {}
        for name in SEARCH5_FILES:
            for line in _lines(R(SEARCH5, name)):
                p = line.split("\t")
                if len(p) > 4 and p[4].strip() == "NONE":
                    self.lat5.setdefault(p[0], name)
        self.o4 = {r["row"]: r["O4 method"] for r in _tsv(R(REVIEWS, "R55", "checked.tsv")) if r["O4 verdict"] == NONE}
        self.e10 = {}
        for path in E10_FILES:
            for line in _lines(path):
                p = line.split()
                if len(p) > 2:
                    self.e10[p[0]] = p[2]
        self.o3 = {r["id"]: r for r in _tsv(R(REVIEWS, "R61", "verdicts.tsv"))}
        self.i25 = {m[1] for f in ("exact_rest.out", "exact_sample.out") for line in _lines(R(REVIEWS, "R57", f))
                    for m in [re.match(r"(N\d+) .* exact NONE$", line)] if m}
        jobs = {}
        for f in ("o2pairs.out", "rl2.out"):
            for line in _lines(R(REVIEWS, "R60", "out", f)):
                p = line.split("\t")
                if len(p) > 2 and re.fullmatch(r"N\d+", p[0]):
                    jobs.setdefault(p[0], []).append(p[2])
        self.o2 = {i for i, st in jobs.items() if st and all(s == "NONE" for s in st)}
        self.f2 = {line.split()[0] for line in _lines(R(REVIEWS, "R59", "rows_os.tsv")) if "\tNONE\t" in line}
        self.r58_cut = set("N10666 N14058 N14132 N20646 N24871 N24954 N25930 N26337 N30800 N30802 N58877 N60734 "
                           "N60749 N60844 N54298".split())  # R58 (4): own join cut at 600 s, or not run
        # E34: every list the decision used has its recorded size in exact arithmetic (so the lists are equal)
        self.e34 = {r["id"]: r["verdict"] for r in _tsv(E34)} if os.path.exists(E34) else {}
        self.md = {f: "\n".join(_lines(R(REVIEWS, f))) for f in {e[0] for d in MD_EVIDENCE.values() for e in d.values()}}

    def _md(self, src, rid):
        e = MD_EVIDENCE.get(src, {}).get(rid)
        if e and re.search(e[1], self.md[e[0]], re.M):
            return True, f"{e[0]}: row line"
        return False, NT_NO_OUTPUT

    def trace(self, rid, search):
        """(traced, evidence or reason) for one exhaustive record, `search` as in searches.tsv."""
        src, _, how = search.partition(": ")
        if src == "check":
            if how.startswith("parallel 3-join"):
                return self._join(rid)
            if how.startswith("parallel 4-ant"):
                return self._ant(rid)
            if how.startswith("parallel 5-search"):
                return self._lat5(rid)
            if how.startswith("parallel 2-c47"):
                return False, NT_FLOAT_TEST + " (R52 Finding 4)"
            if how.startswith("O4 refuter"):
                m = self.o4.get(rid, "")
                if not m:
                    return False, NT_NO_OUTPUT + " (R55/checked.tsv)"
                if "orbsearch" in m or "cp.py" in m or m.startswith("hand"):
                    return True, "R55/checked.tsv: none, " + m[:60]
                return False, NT_MILP + " (R55/checked.tsv)"
            if how.startswith("E10/E11 none"):
                return (True, "E10/E11 (scratch/e10.out, e11.out): none") if self.e10.get(rid) == NONE \
                    else (False, NT_NO_OUTPUT + " (e10.out, e11.out)")
            return False, NT_NO_OUTPUT
        if src == "join":
            ok, ev = self._join(rid)
            if not ok and self.e34.get(rid, "").startswith("EQUAL"):
                return True, "E34/compare.tsv: the join's lists equal the exact lists; join.py's join (R53)"
            return (True, ev) if ok else (False, NT_JOIN_FLOAT + f" (R53: {self.join.get(rid, 'not run')})")
        if src in ("search", "search-final"):
            return self._lat5(rid)
        if src == "ant":
            return self._ant(rid)
        if src == "structure":
            if rid not in self.r58_cut and self.e34.get(rid, "").startswith("EQUAL"):
                return True, "E34/compare.tsv: the lists equal the exact lists; R58's own join on them"
            return False, NT_STRUCT_CUT if rid in self.r58_cut else \
                "R58's own join decided it, on " + NT_FLOAT_LISTS + " (channel lists by join.py)"
        if src == "O3":
            v = self.o3.get(rid, {})
            return (True, "R61/verdicts.tsv: confirmed, " + v["independent (this review)"][:50]) \
                if v.get("verdict") == "confirmed" else (False, NT_O3_ONE)
        if src == "I25":
            return (True, "R57/exact_*.out: exact NONE") if rid in self.i25 else (False, "R57: float-only on this row")
        if src == "O2":
            return (True, "R60/out: every job NONE") if rid in self.o2 else (False, NT_NO_OUTPUT + " (R60/out)")
        if src == "F2":
            return (True, "R59/rows_os.tsv: NONE") if rid in self.f2 else self._md("F2", rid)
        if src == "transfer-b":
            return (True, "R55 (packsearch, integer); R55/checked.tsv: none") if rid in self.o4 \
                else (False, NT_NO_OUTPUT + " (R55)")
        if src in MD_EVIDENCE:
            return self._md(src, rid)
        return False, NT_NO_OUTPUT

    def _join(self, rid):
        v = self.join.get(rid, "")
        return (True, "R53/checked.tsv (exact Rust join): " + v[:40]) if v.startswith(NONE) \
            else (False, NT_NO_OUTPUT + f" (R53: {v or 'not run'})")

    def _ant(self, rid):
        return (True, "R54/checked.tsv: row none (exact lists, own search)") if rid in self.ant \
            else (False, "R54 did not decide this row exactly; " + NT_FLOAT_LISTS)

    def _lat5(self, rid):
        f = self.lat5.get(rid)
        return (True, f"E32/{f}: NONE (Lat5, exact; validated, no Review)") if f \
            else (False, "no exact Lat5 re-run (E32); lattice closing in floating point")
