"""Fix pass of P2: the destination map and the items of each section's work order.

`python drafts/fix/workorders.py map` writes drafts/fix-map.tsv: every numbered statement and table of the frozen
draft (tag FROZEN) with its old number, its destination (new section) and the note of the decision that moves,
renames or drops it. Destinations come from DEST (by source file) and MOVES (by label).

`python drafts/fix/workorders.py items` writes drafts/fix/items-<section>.md: every item (bullet, table row or
paragraph) of the input files that names a statement, an old statement number, an old section or a source file of
that section, verbatim with its source line; items that name none go to items-global.md, to be covered by the
writing guide or placed by hand. Each item lands in every section it names. Run from papers/P2.
"""
import csv
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FROZEN = "signed-difference-sets/P2-pre-fix"
BS = chr(92)
ENVS = ["theorem", "proposition", "lemma", "corollary", "result", "definition", "example", "remark"]
# the frozen draft: source file -> (old section number, new section key)
FILES = [("introduction", "1", "s01"), ("preliminaries", "2", "s02"), ("counting", "3", "s03"),
         ("characters", "4", "s04"), ("primeonce", "5", "s05"), ("descent", "6", "s06+s07"), ("lines", "7", "s08"),
         ("constructions", "8", "s09"), ("moved-from-s2", "8", "s10"), ("census", "9", "s10"), ("method", "10", "s11"),
         ("problems", "11", "s12"), ("appendix", "A", "appD"), ("technical", "B", "appA"), ("data", "C", "appB"),
         ("reach", "D", "appC")]
TITLES = {"s01": "1 Introduction (C11)", "s02": "2 Preliminaries", "s03": "3 Counting conditions",
          "s04": "4 Self-conjugacy and character values", "s05": "5 Primes dividing n exactly once",
          "s06": "6 Field descent", "s07": "7 Multipliers", "s08": "8 Combining several quotients",
          "s09": "9 Constructions", "s10": "10 Application to Gordon's table", "s11": "11 The Lean formalization",
          "s12": "12 Open problems", "appA": "A Further criteria", "appB": "B Computer searches", "appC": "C Tables",
          "appD": "D Index of Lean names", "global": "the whole paper"}
# label -> (destination, note); everything else goes where its file goes
MOVES = {
    "thm:main": ("dropped", "En1: the counts become prose and the family table of §1"),
    "tab:carryover": ("s01", "St4: with the transfer overview (drafts/fix/intro-material.tex)"),
    "rem:fold": ("s02", "En2: Lemma (folding), done"),
    "rem:pds": ("s02", "En2: Result†, done"),
    "thm:mcfarland": ("s02", "St3, En3: Corollary of Result res:mcfarland, done"),
    "rem:mcfarland": ("dropped", "En3: merged into Result res:mcfarland, done"),
    "thm:contracted": ("s02", "St3: Corollary (contractions), done"),
    "res:onezero": ("s03", "St7, St13: new 3.3 'One zero'"),
    "prop:box": ("s04", "En15: a Lemma"),
    "rem:selfconjvalue": ("dropped", "En3: its content becomes the Result as published; thm:selfconjvalue the Corollary"),
    "rem:descent": ("dropped", "En3: its content becomes the Result as published; thm:descent the Corollary"),
    "rem:ma-general": ("dropped", "En3: its content becomes the Result as published; thm:ma the Corollary"),
    "rem:ma-noncyclic": ("s04", "En10: split into the Example and the open question of §12"),
    "rem:halving": ("dropped", "En4: the theorem states the conclusion; the remark goes"),
    "rem:smallexp": ("dropped", "En2: deleted"),
    "thm:block": ("s04", "Mt10: into 4.2 with the identity of rem:defect, before the lines section uses it"),
    "rem:defect": ("s04", "Mt10: its identity moves with thm:block; credit Arasu-Davis-Jedwab (source-check)"),
    "thm:cw195": ("s04", "St7: after cor:macomb, with its proof"),
    "rem:sliceh": ("dropped", "Mt7, En2: out"),
    "thm:fbound": ("s06", ""), "thm:unram": ("s06", ""), "thm:kronecker": ("s06", ""), "thm:inertia": ("s06", ""),
    "ex:inertia": ("s06", ""), "rem:leungschmidt": ("s06", "En2, En3: a Result† or a sentence"),
    "thm:exempt": ("s07", "En3: Corollary of the Result as published"),
    "rem:exempt": ("dropped", "En3: its content becomes the Result as published"),
    "thm:partial": ("s07", "En3: Corollary of the Result as published"),
    "rem:partial": ("dropped", "En3: its content becomes the Result as published"),
    "ex:fmt": ("s07", "En5, Cv35: a Proposition, the set printed"), "ex:smt": ("s07", "En5, Cv35: a Proposition, the set printed"),
    "ex:multconj": ("s07", "En5, Cv35: a Proposition, the set printed"),
    "ex:johnsen": ("s07", "En5, Cv35: a Proposition, the set printed"),
    "prop:johnsensigned": ("s07", ""), "lem:pointmass": ("s07", ""), "thm:defectmult": ("s07", ""),
    "thm:ramified": ("s07", ""), "rem:ramified": ("s07", ""), "prop:ruleq": ("s07", "En8: no 'rule Q'"),
    "prop:forced": ("s07", ""),
    "rem:ils": ("dropped", "En3: its content becomes the Result as published; thm:ils the Corollary"),
    "rem:tan": ("dropped", "En3: its content becomes the Result as published; thm:tan the Corollary"),
    "rem:c7c49": ("s08", "St7: a Proposition† with a full proof in the lines section"),
    "rem:localglobal": ("s10", "St7: three sentences, no numbered remark"),
    "tab:searches": ("appB", "Mt4: with 'Our searches'"),
    "tab:crosstables": ("appC", "Mt6: three sentences in §10, the table to the tables appendix or a supplement"),
}
INPUTS = ["drafts/review-decisions.md", "drafts/structure-review.md", "drafts/source-check.md",
          "drafts/completeness-decisions.md", "drafts/evidence-log.md", "drafts/support-audit.md", "drafts/b1-log.md",
          "drafts/night1-results.md", "drafts/handoff.md"]
OLD_SECTION = {"1": ["s01"], "2": ["s02"], "3": ["s03"], "4": ["s04"], "5": ["s05"], "6": ["s06", "s07"], "7": ["s08"],
               "8": ["s09"], "9": ["s10"], "10": ["s11"], "11": ["s12"], "A": ["appD"], "B": ["appA"], "C": ["appB", "appC"],
               "D": ["appC"]}
LABEL = re.compile(r"\b(?:thm|prop|lem|cor|rem|ex|res|tab):[A-Za-z0-9_-]+")
NUMBER = re.compile(r"(?<![\w.(])((?:1[01]|[1-9]|[A-D])\.\d{1,2})(?![\w.]|\d)")
SECTION = re.compile(r"(?:§|Sections?~?\s|App(?:endix|\.)?\s)(1[01]|[1-9]|[A-D])\b")
MAX_ITEM = 1400
OUR_NUMBERING = {"review-decisions.md", "structure-review.md"}  # files that cite the frozen draft by number and section


def frozen(name: str) -> str:
    out = subprocess.run(["git", "show", f"{FROZEN}:problems/signed-difference-sets/papers/P2/sections/{name}.tex"],
                         capture_output=True, cwd=ROOT)
    return out.stdout.decode("utf-8")


def statements():
    """(old number, kind, label, file) of the frozen draft; tables are numbered through the paper."""
    rows, table = [], 0
    for name, sec, _ in FILES:
        text, n = frozen(name), 0
        if name == "moved-from-s2":
            n = max((int(r[0].split(".")[1]) for r in rows if r[3] == "constructions" and "." in r[0]), default=0)
        pat = re.compile(BS * 2 + r"begin\{(" + "|".join(ENVS + ["table", "longtable"]) + r")\*?\}")
        for m in pat.finditer(text):
            kind = m.group(1)
            end = text.find(BS + "end{" + kind, m.end())
            lab = re.search(BS * 2 + r"label\{([^}]+)\}", text[m.end():end])
            if kind in ("table", "longtable"):
                if not lab or BS + "caption" not in text[m.end():end]:
                    continue
                table += 1
                rows.append((str(table), "table", lab.group(1), name))
            else:
                n += 1
                rows.append((f"{sec}.{n}", kind, lab.group(1) if lab else "", name))
    return rows


def destinations():
    dest = {}
    by_file = {name: new for name, _, new in FILES}
    for num, kind, label, name in statements():
        d, note = MOVES.get(label, (by_file[name], ""))
        dest[label] = (num, kind, name, d, note)
    return dest


def write_map():
    dest = destinations()
    with open(ROOT / "drafts" / "fix-map.tsv", "w", encoding="utf-8", newline="\n") as fh:
        w = csv.writer(fh, delimiter="\t", lineterminator="\n")
        w.writerow(["label", "old number", "kind", "file", "destination", "note"])
        for label, (num, kind, name, d, note) in dest.items():
            w.writerow([label, num, kind, name, d, note])
    count = {}
    for _, _, _, d, _ in dest.values():
        count[d] = count.get(d, 0) + 1
    print(len(dest), "statements and tables;", ", ".join(f"{k} {v}" for k, v in sorted(count.items())))


def items_of(path: Path):
    """(line number, text) per bullet, table row or paragraph."""
    out, buf, start, head = [], [], 0, ""
    for i, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        new = line.startswith(("- ", "* ", "| ", "#")) or not line.strip()
        if new and buf:
            out.append((start, " ".join(buf), head))
            buf = []
        if line.startswith("#"):
            head = line
        if line.strip() and not line.startswith(("#", "|---", "| #", "| ---")):
            if not buf:
                start = i
            buf.append(line.strip())
    if buf:
        out.append((start, " ".join(buf), head))
    return out


def write_items():
    dest = destinations()
    by_number = {num: d for _, (num, kind, _, d, _) in dest.items() if kind != "table"}
    by_label = {label: d for label, (_, _, _, d, _) in dest.items()}
    by_file = {name: new for name, _, new in FILES}
    out = {k: [] for k in TITLES}
    total = 0
    for rel in INPUTS:
        ours = rel.split("/")[-1] in OUR_NUMBERING
        for line, text, head in items_of(ROOT / rel):
            total += 1
            keys = set()
            for lab in LABEL.findall(text):
                keys.add(by_label.get(lab, ""))
            if ours:
                for num in NUMBER.findall(text):
                    keys.add(by_number.get(num, ""))
                for sec in SECTION.findall(text):
                    keys.update(OLD_SECTION[sec])
            else:  # elsewhere a bare number or section is usually another paper's: only the row's own location counts
                first = text.split("|")[1] if text.startswith("|") and text.count("|") > 1 else ""
                for sec in SECTION.findall(first):
                    keys.update(OLD_SECTION[sec])
            for name, new in by_file.items():
                if f"{name}.tex" in text or (not keys and f"{name}.tex" in head):
                    keys.add(new)
            real = set()
            for k in keys:
                real.update(k.split("+")) if k not in ("", "dropped") else None
            for k in sorted(real) or ["global"]:
                out[k].append(f"- `{rel.split('/')[-1]}:{line}` {text[:MAX_ITEM]}{' […]' if len(text) > MAX_ITEM else ''}")
    for k, rows in out.items():
        head = (f"# Items for {TITLES[k]}\n\nEvery item of the input files that names a statement, an old number, an old "
                f"section or a source file of this section (old numbering: the frozen draft, `build/main-pre-fix.pdf`). "
                f"Generated by `drafts/fix/workorders.py items`; {len(rows)} items. An item can name several sections "
                f"and then stands in each.\n\n")
        (ROOT / "drafts" / "fix" / f"items-{k}.md").write_text(head + "\n".join(rows) + "\n", encoding="utf-8", newline="\n")
    print(total, "items;", ", ".join(f"{k} {len(v)}" for k, v in out.items()))


if __name__ == "__main__":
    {"map": write_map, "items": write_items}[sys.argv[1]]()
