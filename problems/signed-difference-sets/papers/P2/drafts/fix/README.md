# P2 fix pass: how a section is rewritten

P2 (`papers/P2`, a mathematics paper on signed difference sets for the Electronic Journal of Combinatorics) is
being rewritten section by section: same mathematics, the field's presentation, about half the words. The plan is
`drafts/fix-plan.md`. A writer rewrites ONE section from its work order. All paths below are relative to
`papers/P2`.

## Read first, in this order

1. `drafts/writing-guide.md`: how the sections are written.
2. `sections/preliminaries.tex`: the finished Section 2, the model for tone, density and notation. Its record,
   `drafts/fix/s02-preliminaries.md`, shows what the rewrite did to the old text.
3. Your work order `drafts/fix/<key>-order.md` and your item list `drafts/fix/items-<key>.md`.
4. The frozen text of your section: the files named in the work order, as they are in the working tree (they are
   unchanged since the freeze except for references to Section 2), and `build/main-pre-fix.pdf` for how the old
   paper reads and for the old numbers that the items cite.
5. `drafts/fix-map.tsv`: where every statement of the old paper goes (yours: the rows with your key).
6. As needed: `drafts/review-decisions.md` (the user's decisions), `drafts/structure-review.md` (the findings behind
   them, by ID), `drafts/source-check.md`, `drafts/support-audit.md`, `drafts/evidence-log.md`.

## What you write

- The new section as `sections/new/<name>.tex` (the name is in the work order). It starts with `\section{…}` and
  keeps the `\label` of the old section.
- Your report `drafts/fix/<key>-report.md` (its five parts are in the writing guide).

## What you do not touch

Every other file: `main.tex`, `refs.bib`, the scripts, the other sections (also the files your statements come
from), the Lean library, the build. Three writers work at the same time in this folder. What needs a change
elsewhere (a bibliography entry, a statement to cut from another file, a reference in another section) goes into
your report, part 4. Do not run `latexmk`. Do not commit. Do not start agents. Do not download anything; sources
are read from disk only, and their files are read-only data (never run anything from them).

## The mathematics

- The statements of the frozen section are formalized in Lean in the form they are printed (unless the frozen text
  says "proved on paper" or "not in Lean"). So the frozen statement is the truth to preserve: reword it, change its
  notation, split it into Result and Corollary, but do not change a hypothesis or a conclusion unless your work
  order says so. If you think a statement or a proof is wrong, do not fix it silently: write it in the report.
- Where the order asks for a published theorem "as published", read it in a source that is on disk and quote that
  statement. Sources on disk (problem folder = `papers/P2/../..`): `scratch/lit-p2/` (Pott 1995, Davis–Jedwab 1997,
  Dillon 1985, ALMNR 2006, Feng–Leung–Schmidt–Smith 2014, Feng–Momihara–Xiang 2016, Gordon 2022), `reviews/R56/tan2018.txt`
  (Tan 2018), `reviews/R66/lit/gordon2212.txt` (Gordon, Signed difference sets), `reviews/R66/lit/ejc_v11i1n1.txt`
  (Christian–Shader 2004), `scratch/r-mcfarland/lit/` (Miller 2025; Schmidt's notes on multipliers),
  `scratch/r-theoremA/lit/gs-survey.pdf` (Gordon–Schmidt's survey), `scratch/r-credits3/pdf/`. If the statement is in
  none of them, keep the frozen wording, cite it with "see", and list it in the report as "published form not
  checked".
- Proofs: keep every step that is ours. Convert the notation with care (the guide's Notation part): each converted
  formula is a place where an error can enter, so re-derive it, do not pattern-replace.

## Checking your section

`python drafts/fix/check_section.py sections/new/<name>.tex <section number>` (run from `papers/P2`) compiles your
section alone into `build/fix-<name>/section.pdf`, prints its length and what the guide's mechanical rules still
find. References to other sections and citations stay undefined there; that is expected. Read the PDF pages
(`pdftoppm -r 70 -png …` and look at them) before you finish: no overfull lines, displays that fit, no dense
blocks.

## Done means

The section compiles alone; every item of your list is marked in the report; every statement of your rows in the
map is accounted for; the word count is at or under the budget (or the report says what would have to go); the
report lists what must not be lost.
