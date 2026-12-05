"""R147: every numbered statement of P2 against the rows of Appendix D; every dagger and "not formalized" in the text.

Run from the problem folder: python reviews/R147/rows.py > reviews/R147/rows.out
"""
import re
from pathlib import Path

P2 = Path("papers/P2")
ENVS = ("theorem", "lemma", "proposition", "corollary", "example", "result", "remark")
BEGIN = re.compile(r"\\begin\{(" + "|".join(ENVS) + r")(d?)\}")
LABEL = re.compile(r"\\label\{([^}]*)\}")
ROW = re.compile(r"^(?:Thm\.|Lemma|Prop\.|Cor\.|Ex\.|Result|Rem\.)~\\ref\{([^}]*)\}")

rows = {}
for line in (P2 / "sections" / "appendix.tex").read_text(encoding="utf-8").splitlines():
    m = ROW.match(line)
    if m:
        rows[m.group(1)] = line

order = ["introduction", "preliminaries", "counting", "characters", "primeonce", "fielddescent", "multipliers", "lines",
         "constructions", "census", "method", "problems", "technical", "searches", "tables", "ai", "abstract"]
seen = set()
print("== numbered statements without a row (remarks listed separately) ==")
remarks_without = []
daggers = []
for sec in order:
    lines = (P2 / "sections" / f"{sec}.tex").read_text(encoding="utf-8").splitlines()
    for i, line in enumerate(lines):
        m = BEGIN.search(line)
        if not m:
            continue
        env, d = m.group(1), m.group(2)
        lab = LABEL.search(line) or (LABEL.search(lines[i + 1]) if i + 1 < len(lines) else None)
        label = lab.group(1) if lab else None
        seen.add(label)
        if d:
            daggers.append((sec, i + 1, env, label, rows.get(label, "NO ROW")[:160]))
        if label not in rows:
            if env == "remark":
                remarks_without.append((sec, i + 1, label))
            else:
                print(f"{sec}.tex:{i + 1} {env}{d} {label}")
print("\n== daggered statements and their rows ==")
for t in daggers:
    print(*t)
print("\n== rows whose label is not a statement ==")
for lab in rows:
    if lab not in seen:
        print(lab)
print("\n== remarks without a row ==")
for t in remarks_without:
    print(*t)
print("\n== 'not formalized' / 'formalized' / 'Lean' in the running text (not method.tex, appendix.tex) ==")
for sec in order:
    if sec in ("method", "appendix"):
        continue
    for i, line in enumerate((P2 / "sections" / f"{sec}.tex").read_text(encoding="utf-8").splitlines()):
        if re.search(r"formaliz|\bLean\b|\\lean\{|dagger", line):
            print(f"{sec}.tex:{i + 1}: {line.strip()[:220]}")
