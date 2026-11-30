# C8b: §9 restructured, new §11 "Open problems" (log)

2026-11-30. Not committed. Build: `latexmk` (default `build/`). Plan: frame.md, last note ("§9 restructure").

## Outline (pages of build/main.pdf, 80 pp.)

- §9 The status of Gordon's table (`sec:census`, alias `sec:tables`): foot of p. 40 to p. 50; about 9.3 pp. of its own
  (plus the holding Figure open, 0.4 p., at the top of p. 41). Opening: 5 lines.
  - 9.1 Gordon's table (`sec:gordon-table`), p. 41: 0.5 p. (target 0.75).
  - 9.2 Settling the cases (`sec:settling`), pp. 41–43: 1.9 pp. (target 2).
  - 9.3 Other sources and corrections (`sec:sources`), pp. 43–45: 1.9 pp. (target 2).
  - 9.4 The open cases (`sec:open`), pp. 45–49: 3.8 pp. (target 2.5; nothing cut, see below).
  - 9.5 Difference sets and weighing matrices (`sec:beyond`, `sec:dscw`), pp. 49–50: 1.2 pp. (target 1.5).
- §10 (`sec:method`, unchanged), pp. 50–51.
- §11 Open problems (`sec:problems`, new `sections/problems.tex`), pp. 51–52: 0.8 p.
- "How this work was done" (ai.tex) stays last before the references, so after §11.

## What changed

- 9.1: the old "Gordon's table" paragraphs. New: one clause (signed difference sets contain the difference sets and the
  group-developed weighing matrices, Section sec:beside), the name "Gordon's table, or the table", a pointer to 9.3.
- 9.2: the sieve rule, the seven steps as a procedure ("How to attack a case" merged in), Figure sieve, the new
  Table `tab:overlap` (family: Credited, Reach, Earlier, Only it), a new paragraph on the overlap, the basis paragraph
  (scan or certificate; Table reach; Baumert), the flow, and a closing "Which tests to run first".
  - The per-family "Credited / reach / only this family" numbers left the enumerate for `tab:overlap`.
  - New macros (census.py, from data/sieve.tsv): `\sieveEarlier<Family>` (reach minus credited), `\sieveSeveral`,
    `\sieveThree`, `\sieveBoth<A><B>` (all pairs), `\sieveCheapShare` (counting + characters, % of the cases we settle).
    Asserts: the three largest pairs, who loses most to earlier families, the two largest reaches (the text names them).
  - New sentence: the overlap is a lower bound (a search criterion with no table-wide test reaches only its certificates).
- 9.3: corrections (res:onezero, tab:corrections, the D6 sentence) and Gordon's update unchanged; the state of the table:
  intro, tab:state, one paragraph on the sources; "Who was first"; "The data file".
- 9.4: opens with the count, the Lean rule and the split of the open cases by the strongest outside evidence (moved from
  the old "state of the table"), with the open-in-every-source count and the frontier; then unchanged: by order, why they
  are open (tab:opentypes), our searches (tab:searches, tab:smallest), the worked case, rem:localglobal, rem:c7c49; a last
  line points to §11.
- 9.5: the old "Beyond signed difference sets", text unchanged, renamed.
- §11: the ten problems, text unchanged except the pointers back to Section 9.4 (problems 1, 4, 5, 6, 7, 8) and a
  three-line opening.

## Cut or merged (exactly)

- Cut: "Masselot's census" is now "Masselot" in §9; "our census credits" is "the sieve credits" (twice).
- Cut as duplicates of Table state: "\masselotOverlap{} of them are cases we settle" (the Ours column); "Two of the
  sources are AI-generated preprints … and Johnson's dataset was produced by AI systems" is said once, in the sources
  paragraph; "Johnson's dataset has a second version of 29 November" (kept as "version 1.1 of 29 November").
- Cut: the old section opening (replaced); "Figure sieve … can be read as a procedure" (now "it is also a procedure");
  "For each family we give …" (now the table's caption and its lead-in); "the corrections below" / "above" are
  section references.
- Added in the sources paragraph: "\johnsonClaim{} by a verdict that is claimed with no public evidence" (was in the
  table only).
- No fact dropped. ProofXiv A/B: what they decide and their evidence are in the table only, as before.

## Labels

- New: `sec:gordon-table`, `sec:settling`, `sec:sources`, `sec:dscw` (with `sec:beyond`), `sec:problems`, `tab:overlap`.
- Removed: `sec:census-table` (reach.tex now cites `sec:settling`), `sec:open-problems` (no reference existed).
- Kept: `sec:census`, `sec:tables`, `sec:corrections`, `sec:state`, `sec:open`, `sec:open-why`, `sec:open-search`,
  `sec:open-worked`, `sec:beyond`, all table, figure and statement labels.
- overview.py: the legend of Table reach cites `sec:settling` (was `sec:census`).

## Other files

- main.tex: `\input{sections/problems}` after method, before ai; two comments reworded.
- figures/sieve.tex: comment only. sections/reach.tex: the one reference.
- appendix.py not touched (§11 has no numbered statement).

## "census" elsewhere (not changed)

- "Masselot's census" (his own work): counting.tex:94, descent.tex:276, constructions.tex:330, 359; refs.bib (his title).
- Names of files and scripts: sections/census.tex, census.py, build/census.tex, data/census/; comments in latexmkrc
  ("the census by family (§9)"), main.tex line 22, sieve.py, overview.py, figures.py.
- frame.md's section table still says "Census and open cases" for §9 and has no §11 row.

## Build

- `latexmk`: exit 0; 0 LaTeX warnings (no undefined reference or citation); bibtex: only the old "missing pages";
  3 overfull boxes (2.3 pt in Table state, as before; two outside §9).
- data/cases.tsv, sieve.tsv unchanged against git.

## Unsure

- 9.4 is 3.8 pp. against 2.5: all of it is content that had to stay. To reach 2.5: move the five proof steps of
  rem:c7c49 (0.4 p.) and the worked case's search paragraph to an appendix, or drop the two bullet lists under "Why they
  are open" in favour of the table. Not done.
- 9.1 is 0.5 p. against 0.75: I added nothing about Gordon's 2022 paper that I could not source from our files (its
  contents, the tables in the paper itself, 2022 preprint vs 2023 journal).
- "they contain the difference sets and the group-developed weighing matrices" and "His … Repository": my wording.
- Table overlap is new (the numbers were in the enumerate); the pair counts count a case reached by three families in
  each of its pairs.
- "Which tests to run first" is 3 sentences of advice from the counts; "cost the most" rests on the old sentence "the
  most expensive of the general tests", not on measured times.
- "Who was first" does not explain why sources public after our repository (Johnson, 4ndrxxs) are first on some cases.
- Problems 2, 3 (Lander, Ma–Schmidt) have no pointer to 9.4: they are not tied to the table. Problem 9, 10 rely on the
  opening's sentence for the labels E and N.
- Scratch helpers: scratch/c8b/ (restructure.py, fix1.py, census-before.tex = the C8 version).
