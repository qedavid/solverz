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

## From wave 1 (Sections 3, 4 and 5 are done: read one of them besides Section 2)

- The finished sections are `sections/counting.tex`, `sections/characters.tex` and `sections/primeonce.tex`; their
  reports `drafts/fix/s03-report.md`, `s04-report.md` and `s05-report.md` show the form of a good report.
- The budgets were exceeded by 10 to 25 per cent, mostly by restating hypotheses in every named statement and by
  Result + Corollary pairs. That is accepted where the mathematics needs it. Do not add explanation beyond the
  frozen text; where you are over budget, list in the report what could be cut or moved, in the order you would
  take it.
- Do not make a statement more general than the frozen one, even when the proof gives more, unless the formalized
  statement has that generality and the report says where you read it.
- An Example names its case in the form "with parameters $(v,k,\lambda)$ in $<group>$" (one group, on the same line
  as "in"): a script reads it.
- Labels of statements that turn into running text (a remark that becomes a sentence) are listed in the report
  with every place that refers to them.
- Notation of Sections 2 to 5 that you may need: Result `res:turyn` (Turyn's lemma as published) and Corollary
  `thm:turyn`; `res:ma` and `thm:ma`; `prop:divided`; `thm:halving` (a), (b); Lemma `rem:defect`; Theorem
  `thm:block`; Definition `def:slice`; Theorem `thm:slice`; Corollary `cor:ruleP` (large primes); Theorem
  `thm:ruleR` (the multiplier theorem for p ∥ n); the paragraph "Lifting characters" with `eq:lift` in Section 5.1.
- Section 4 is being put into the paper while you work: other files may still say "Result" where the statement is
  now a Corollary. Ignore that; refer to statements by label with the right kind word.

## From wave 2 and the trim pass (Sections 2 to 8 are done)

- The finished sections are now also `sections/fielddescent.tex`, `sections/multipliers.tex`, `sections/lines.tex`.
- The user accepts a long paper but no dead weight. The guide has a new part, "Nothing twice, nothing the reader has
  elsewhere": no proof of a known theorem, a shared hypothesis named once ("the setting (M)", Section 4.2), one
  statement per fact, no description of searches in theory sections, no retelling of cited papers, one example per
  theorem. Apply it from the start. `drafts/fix/trim-cuts.md` shows what it removed from Sections 3 to 8.
- **The budget in your work order is strict now.** The earlier writers were 20 per cent over and the text had to be
  cut afterwards. If you cannot meet it without losing a result or a proof of ours, stop adding, finish, and list in
  the report what you would cut next.
- Numbers in the text are macros generated from the data; never type a count.

## Done means

The section compiles alone; every item of your list is marked in the report; every statement of your rows in the
map is accounted for; the word count is at or under the budget (or the report says what would have to go); the
report lists what must not be lost.
