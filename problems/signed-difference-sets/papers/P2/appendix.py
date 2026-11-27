"""Writes sections/appendix.tex: every numbered statement of the paper with its claims and their Lean names.

A statement's claims are read from the `% C<n>` comment on its \\begin line (or on its \\label line); each claim's Lean names come
from the Lean column of ../../claims/_claims.md. Run it after a change to the statements or the claims.
"""
import re
from pathlib import Path

HERE = Path(__file__).parent
PROBLEM = HERE.parents[1]
SECTIONS = ["preliminaries", "results", "constructions", "tables"]
ENVS = ("theorem", "lemma", "proposition", "corollary", "example")
BEGIN = re.compile(r"\\begin\{(" + "|".join(ENVS) + r")\}(?:\[[^\n]*?\])?(?:\\label\{([^}]*)\})?\s*(?:%\s*(.*))?$")


def lean_names() -> dict[str, str]:
    names = {}
    for line in (PROBLEM / "claims" / "_claims.md").read_text(encoding="utf-8").splitlines():
        cells = [c.strip() for c in re.split(r"(?<!" + "\\\\" + r")\|", line)]
        m = re.match(r"\[(C\d+)\]", cells[1]) if len(cells) > 6 else None
        if m:
            names[m.group(1)] = cells[5]
    return names


def statements() -> list[tuple[str, str, list[str]]]:
    out = []
    for sec in SECTIONS:
        lines = (HERE / "sections" / f"{sec}.tex").read_text(encoding="utf-8").splitlines()
        for i, line in enumerate(lines):
            m = BEGIN.search(line)
            if not m:
                continue
            env, label, comment = m.group(1), m.group(2), m.group(3) or ""
            if label is None:  # label on the next line
                nxt = re.search(r"\\label\{([^}]*)\}\s*(?:%\s*(.*))?", lines[i + 1] if i + 1 < len(lines) else "")
                if nxt:
                    label, comment = nxt.group(1), comment or (nxt.group(2) or "")
            claims = re.findall(r"C\d+", comment)
            if label and claims:
                out.append((env, label, claims))
    return out


def tex_lean(s: str) -> str:
    names = [n.strip().strip("`") for n in s.split(",") if n.strip() and n.strip() != "—"]
    return ", ".join(r"\lean{" + n.replace("_", r"\_") + "}" for n in names) or "---"


def main() -> None:
    names = lean_names()
    rows = []
    for env, label, claims in statements():
        ref = {"theorem": "Thm.", "lemma": "Lemma", "proposition": "Prop.", "corollary": "Cor.", "example": "Ex."}[env]
        lean = "; ".join(tex_lean(names.get(c, "—")) for c in dict.fromkeys(claims))
        rows.append(f"{ref}~\\ref{{{label}}} & {', '.join(dict.fromkeys(claims))} & {lean}\\\\")
    body = "\n".join(rows)
    (HERE / "sections" / "appendix.tex").write_text(r"""\section{Statements and their Lean names}\label{app:lean}

Every statement of this paper that a case or a set rests on is a theorem of the library in~\repo{} at the tag
\texttt{signed-difference-sets/p2-baseline}, namespace \lean{SignedDifferenceSets}. The table lists, for each numbered statement, the
repository's claims behind it and their main Lean names; the claim files give every auxiliary lemma, the tests and the case files. Every
settled case is a theorem \lean{¬ HasSDS G k λ} or \lean{HasSDS G k λ} in a case file, listed with the case in the repository's table
\texttt{instances.csv}, which also records its Solution; every set is in \texttt{objects/}.

\begingroup\small
\begin{longtable}{@{}p{0.16\textwidth}p{0.14\textwidth}p{0.64\textwidth}@{}}
\toprule
Statement & Claims & Lean\\
\midrule
\endhead
""" + body + r"""
\bottomrule
\end{longtable}
\endgroup
""", encoding="utf-8", newline="\n")
    print(len(rows), "statements")


if __name__ == "__main__":
    main()
