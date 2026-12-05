"""Statement map of P2's fix pass.

`python drafts/fix/fixmap.py list` writes drafts/fix/statements.tsv: every numbered statement, table and figure of the
sources named in main.tex, in order, with its number (from build/main.aux), label, kind, name, claim ID and file.
`python drafts/fix/fixmap.py check` compares the labels in the sources with drafts/fix-map.tsv (the destinations,
kept by hand): a label of the map marked kept or moved must exist, one marked dropped or archived must not.
Run from papers/P2.
"""
import csv
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
KINDS = ["theorem", "proposition", "lemma", "corollary", "result", "definition", "example", "remark", "table", "figure"]
OUT = ROOT / "drafts" / "fix" / "statements.tsv"
MAP = ROOT / "drafts" / "fix-map.tsv"
GONE = {"dropped", "archive"}
BS = chr(92)


def sources():
    main = (ROOT / "main.tex").read_text(encoding="utf-8")
    body = main[main.index(BS + "begin{document}"):]
    return [ROOT / f"{m}.tex" for m in re.findall(r"^\\input\{(sections/[^}]+)\}", body, flags=re.M)]


def numbers():
    aux = ROOT / "build" / "main.aux"
    res = {}
    if aux.exists():
        for m in re.finditer(r"\\newlabel\{([^}]+)\}\{\{([^}]*)\}\{(\d+)\}", aux.read_text(encoding="utf-8", errors="replace")):
            res[m.group(1)] = (m.group(2), m.group(3))
    return res


def balanced(s, i):
    """The text of the [...] group starting at s[i] == '[', braces respected."""
    depth, j = 0, i + 1
    while j < len(s):
        c = s[j]
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
        elif c == "]" and depth == 0:
            return s[i + 1:j]
        j += 1
    return ""


def statements():
    num = numbers()
    rows = []
    for f in sources():
        text = f.read_text(encoding="utf-8")
        sec = ""
        pat = re.compile(r"\\(section|subsection|subsubsection)\*?\{|\\begin\{(" + "|".join(KINDS) + r")\*?\}")
        for m in pat.finditer(text):
            if m.group(1):
                if m.group(1) != "subsubsection":
                    end = text.index("\n", m.end())
                    title = text[m.end():end].rsplit("}", 1)[0]
                    sec = title if m.group(1) == "section" else sec.split(" / ")[0] + " / " + title
                continue
            kind = m.group(2)
            end = text.find(BS + "end{" + kind, m.end())
            block = text[m.end():end]
            name = balanced(block, 0) if block.startswith("[") and kind not in ("table", "figure") else ""
            lab = re.search(r"\\label\{([^}]+)\}", block)
            if kind in ("table", "figure"):
                cap = re.search(r"\\caption", block)
                if not lab or not cap:
                    continue
            label = lab.group(1) if lab else ""
            first = block[:block.index("\n")] if "\n" in block else block
            claim = ", ".join(re.findall(r"\bC\d+[a-z']?(?:\([a-z]\))?", first.split("%", 1)[1])) if "%" in first else ""
            n, page = num.get(label, ("", ""))
            name = re.sub(r"\s+", " ", name)
            rows.append([n, page, kind, label, name[:110], claim, f.stem, sec])
    return rows


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else "list"
    rows = statements()
    if cmd == "list":
        with open(OUT, "w", encoding="utf-8", newline="\n") as fh:
            w = csv.writer(fh, delimiter="\t", lineterminator="\n")
            w.writerow(["number", "page", "kind", "label", "name", "claims", "file", "section"])
            w.writerows(rows)
        kinds = {}
        for r in rows:
            kinds[r[2]] = kinds.get(r[2], 0) + 1
        print(len(rows), "rows;", ", ".join(f"{k} {v}" for k, v in kinds.items()), "; no label:", sum(1 for r in rows if not r[3]))
    elif cmd == "check":
        have = {r[3] for r in rows if r[3]}
        bad = 0
        with open(MAP, encoding="utf-8") as fh:
            for row in csv.DictReader(fh, delimiter="\t"):
                gone = row["destination"].split(":")[0] in GONE
                if gone == (row["label"] in have):
                    bad += 1
                    print(("still present: " if gone else "missing: ") + row["label"])
        print("map check:", "ok" if not bad else f"{bad} mismatches")
        sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
