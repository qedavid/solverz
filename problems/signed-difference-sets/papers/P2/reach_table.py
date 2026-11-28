"""Writes sections/reach.tex, the reach table of Section 6, from data/reach.tsv (curated by data/curate_reach.py from the scan in
data/reach-scan/). Run it after the scan or the curation changes."""
import csv
from pathlib import Path

HERE = Path(__file__).parent
REF = {"thm": "Thm.", "prop": "Prop.", "cor": "Cor.", "lem": "Lemma", "sec": r"\S"}


def fmt(n: int) -> str:
    return f"{n:,}".replace(",", "{,}")


def main() -> None:
    rows = list(csv.DictReader((HERE / "data" / "reach.tsv").open(encoding="utf-8"), delimiter="\t"))
    rows.sort(key=lambda r: -int(r["reach"]))
    body, notes = [], []
    for r in rows:
        ref = REF[r["label"].split(":")[0]] + r"~\ref{" + r["label"] + "}"
        mark = r"\textsuperscript{$*$}" if r["note"] else ""
        if r["own"] != r["settled"]:
            mark += r"\textsuperscript{$\dagger$}"
            notes.append(rf"$^\dagger$\,Reproduces {fmt(int(r['own']))} of its {fmt(int(r['settled']))} cases; the others need an orbit search.")
        body.append(f"{r['name']} & {ref} & {fmt(int(r['settled']))} & {fmt(int(r['reach']))}{mark} & {fmt(int(r['unique']))}\\\\")
    (HERE / "sections" / "reach.tex").write_text(r"""\begingroup\small
\begin{longtable}{@{}p{0.42\textwidth}p{0.2\textwidth}rrr@{}}
\caption{Reach of each criterion alone (computed, not Lean-certified).}\label{tab:reach}\\
\toprule
Criterion & Statement & Settled & Reach & Unique\\
\midrule
\endfirsthead
\toprule
Criterion & Statement & Settled & Reach & Unique\\
\midrule
\endhead
""" + "\n".join(body) + r"""
\bottomrule
\multicolumn{5}{@{}p{0.95\textwidth}@{}}{\footnotesize Unique: the cases this criterion kills and no other criterion of the table does. $^*$\,Lower bound: the scan ran out of time on a few cases. """ + " ".join(notes) + r"""}
\end{longtable}
\endgroup
""", encoding="utf-8", newline="\n")
    print(len(body), "rows")


if __name__ == "__main__":
    main()
