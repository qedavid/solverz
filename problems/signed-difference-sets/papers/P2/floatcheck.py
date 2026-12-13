"""Checks where the numbered floats of P2 land, after a build (not part of it).

    python floatcheck.py

For every numbered table and figure: its page, the (sub)section it lands in (from the order of the entries in
build/main.aux, written at shipout), the (sub)section it is defined in (from the sources, in \\input order) and the
page of its first \\ref (build/main.synctex.gz): the first in running text of the (sub)section that defines it, else the
first in running text, else any (refs inside tables and figures count last). Exit 1 if a float lands outside its
(sub)section or more than MAX_PAGES_FROM_REF pages from that reference."""
import gzip
import os
import re
import sys
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
AUX = HERE / "build" / "main.aux"
SYNCTEX = HERE / "build" / "main.synctex.gz"
MAIN = HERE / "main.tex"
MAX_PAGES_FROM_REF = 1
FLOAT_PREFIXES = ("tab", "fig")
HEADING_LEVELS = ("section", "subsection")

TOC = re.compile(r"\\@writefile\{toc\}\{\\contentsline \{(section|subsection)\}\{\\numberline \{([^}]*)\}")
LIST = re.compile(r"\\@writefile\{lo[tf]\}\{\\contentsline \{(table|figure)\}\{\\numberline \{([^}]*)\}.*\}\{(\d+)\}\{[^}]*\}"
                  r"\\protected@file@percent \}$")
NEWLABEL = re.compile(r"\\newlabel\{((?:" + "|".join(FLOAT_PREFIXES) + r"):[^}]*)\}\{\{([^}]*)\}\{(\d+)\}")
SRC_HEADING = re.compile(r"\\(section|subsection)\{")
SRC_LABEL = re.compile(r"\\label\{((?:" + "|".join(FLOAT_PREFIXES) + r"):[^}]*)\}")
SRC_REF = re.compile(r"\\(?:ref|Cref|cref|autoref)\{([^}]*)\}")
SRC_INPUT = re.compile(r"\\input\{([^}]*)\}")
SRC_ENV = re.compile(r"\\(begin|end)\{(table|figure|longtable)\*?\}")
BEGIN_DOCUMENT = r"\begin{document}"


@dataclass(frozen=True)
class Ref:
    path: Path
    line: int
    heading: str
    in_float: bool


@dataclass
class Float:
    label: str
    kind: str = ""
    number: str = ""
    page: int = 0
    lands: str = ""  # the heading in force where it is shipped out
    defined: str = ""  # the heading in force where it is defined in the sources
    ref_page: int | None = None


def strip_comment(line: str) -> str:
    m = re.search(r"(?<!\\)%", line)
    return line[:m.start()] if m else line


def resolve(name: str) -> Path:
    p = HERE / name
    return p if p.suffix == ".tex" and p.exists() else p.with_name(p.name + ".tex")


def walk_sources(path: Path, out: list[tuple[Path, int, str]]) -> None:
    """Every source line in \\input order, comments stripped."""
    for i, raw in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        line = strip_comment(raw)
        pos = 0
        for m in SRC_INPUT.finditer(line):
            out.append((path, i, line[pos:m.start()]))
            walk_sources(resolve(m.group(1)), out)
            pos = m.end()
        out.append((path, i, line[pos:]))


def source_positions() -> tuple[dict[str, str], dict[str, list[Ref]]]:
    """Float label -> numbered heading index ("3.0", "3.2") where defined; label -> where it is referenced."""
    lines: list[tuple[Path, int, str]] = []
    walk_sources(MAIN, lines)
    defined: dict[str, str] = {}
    refs: dict[str, list[Ref]] = {}
    started, sec, sub, depth = False, 0, 0, 0
    for path, i, text in lines:
        if BEGIN_DOCUMENT in text:
            started = True
        if not started:
            continue
        for m in SRC_HEADING.finditer(text):
            if m.group(1) == "section":
                sec, sub = sec + 1, 0
            else:
                sub += 1
        for m in SRC_LABEL.finditer(text):
            defined[m.group(1)] = f"{sec}.{sub}"
        for m in SRC_ENV.finditer(text):
            depth += 1 if m.group(1) == "begin" else -1
        for m in SRC_REF.finditer(text):
            for key in m.group(1).split(","):
                refs.setdefault(key.strip(), []).append(Ref(path, i, f"{sec}.{sub}", depth > 0))
    return defined, refs


def aux_positions(floats: dict[str, Float]) -> dict[str, str]:
    """Fills kind, number, page, landing heading index; returns heading index -> printed number."""
    by_number: dict[tuple[str, str], tuple[int, str]] = {}
    names: dict[str, str] = {}
    sec, sub, sec_name, sub_name = 0, 0, "", ""
    for line in AUX.read_text(encoding="utf-8", errors="replace").splitlines():
        if m := TOC.match(line):
            if m.group(1) == "section":
                sec, sub, sec_name = sec + 1, 0, m.group(2)
                names[f"{sec}.0"] = sec_name
            else:
                sub, sub_name = sub + 1, m.group(2)
                names[f"{sec}.{sub}"] = sub_name
        elif m := LIST.match(line):
            by_number[(m.group(1), m.group(2))] = (int(m.group(3)), f"{sec}.{sub}")
        elif m := NEWLABEL.match(line):
            f = floats.setdefault(m.group(1), Float(m.group(1)))
            f.number, f.page = m.group(2), int(m.group(3))
    for f in floats.values():
        f.kind = "table" if f.label.startswith("tab") else "figure"
        if (f.kind, f.number) in by_number:
            f.page, f.lands = by_number[(f.kind, f.number)]
    return names


def synctex_pages() -> dict[tuple[str, int], int]:
    """(normalized file, line) -> first page with a record of that line."""
    inputs: dict[str, str] = {}
    first: dict[tuple[str, int], int] = {}
    page = 0
    rec = re.compile(r"^[hvxkg$\[(]([0-9]+),([0-9]+):")
    with gzip.open(SYNCTEX, "rt", encoding="utf-8", errors="replace") as fh:
        for line in fh:
            if line.startswith("Input:"):
                tag, name = line[6:].rstrip("\n").split(":", 1)
                inputs[tag] = os.path.normcase(os.path.normpath(name))
            elif line.startswith("{"):
                page = int(line[1:])
            elif m := rec.match(line):
                key = (inputs.get(m.group(1), ""), int(m.group(2)))
                first.setdefault(key, page)
    return first


def page_of(pages: dict[tuple[str, int], int], path: Path, line: int) -> int | None:
    """The page of a source line, else of the nearest line before it with a record."""
    name = os.path.normcase(os.path.normpath(str(path)))
    for back in range(line, max(0, line - 40), -1):
        if (name, back) in pages:
            return pages[(name, back)]
    return None


def main() -> int:
    defined, refs = source_positions()
    floats = {label: Float(label, defined=where) for label, where in defined.items()}
    names = aux_positions(floats)
    pages = synctex_pages()
    bad = 0
    print(f"{'float':<10}{'label':<22}{'page':>5}{'ref p.':>7}  {'lands in':<9}{'defined in':<11}verdict")
    for f in sorted((f for f in floats.values() if f.number), key=lambda f: (f.kind, int(f.number))):
        mine = refs.get(f.label, [])
        for pick in ([r for r in mine if not r.in_float and r.heading == f.defined], [r for r in mine if not r.in_float],
                     mine):
            ref_pages = [p for p in (page_of(pages, r.path, r.line) for r in pick) if p]
            if ref_pages:
                f.ref_page = min(ref_pages)
                break
        lands, defd = names.get(f.lands, f.lands), names.get(f.defined, f.defined)
        faults = []
        # a float at the top of the page after its reference may sit under the next heading (Table 1; the user, 2026-12-13)
        if f.lands != f.defined and not (f.ref_page is not None and 0 <= f.page - f.ref_page <= 1):
            faults.append("other section")
        if f.ref_page is None:
            faults.append("no ref")
        elif abs(f.page - f.ref_page) > MAX_PAGES_FROM_REF:
            faults.append(f"{f.page - f.ref_page:+d} pages from ref")
        bad += bool(faults)
        print(f"{f.kind.title()} {f.number:<4}{f.label:<22}{f.page:>5}{f.ref_page or '-':>7}  {lands:<9}{defd:<11}"
              + (", ".join(faults) or "ok"))
    print(f"{bad} of {sum(1 for f in floats.values() if f.number)} floats misplaced")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
