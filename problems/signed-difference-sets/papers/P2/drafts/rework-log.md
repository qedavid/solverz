# P2 rework after the user's read (R1 to R9, 2026-12-13)

Decisions: `review-decisions.md`, last block. Occurrence map: `rework-map.md`. Paths relative to `papers/P2`.
Build: `python -I scratch/paper-build.py rework` from the problem folder, after each decision.

## R1 Figure 1 from version 2.0

- `figures.py`: the bars are now the cases open in version 2.0 (`numbers.split`'s reference), by band, in three
  segments: settled here (`split.ours`), verified here (`split.published` + `split.johnson`), not settled here
  (`split.still_open`). He and Wu's and the v1.2 segments are gone. The number above each bar is the count open in every
  source, from census.py's `unionOpenBand{A..E}`. The y-axis end is computed (`figOpenYmax`); `figOpenOther` (unused) is
  gone.
- Asserts: totals against `openAfterHeWu` = `gordonVtwoOpen`, `ourRows`, `sieveElsewhere` = `correctionsOpen` +
  `johnsonCertified`, `stillOpen`; per band: the three segments sum to the band's cases open in v2.0 (counted apart),
  not settled here = `openBand{A..E}`, open everywhere <= not settled here; the band labels sum to `unionOpen`.
- `figures/open.tex`: the plot and legend (three segments); the caption names only what the bars show. Deleted from the
  caption: v1.2's open count, He and Wu's count, v2.0's decided count, the settled/verified/open-everywhere counts. All
  are in 10.1 (history) or Table 5 (10.4); nothing moved.
- `latexmkrc`: comment only (figures.py now also reads build/census.tex; it already ran after census.py).
- `sections/introduction.tex`: "shows the open cases by group order, before and after" -> "shows these cases by group
  order" (the figure no longer shows a before).
- Commit: ecb20669 (map: 9b7065d9).

## R2 Conventions, one home

- `sections/introduction.tex` 1.4: kept "Each criterion that settles a case is proved once in Lean, in general form",
  then one sentence pointing to Section 2 (`sec:conventions`) and Section 11; the paragraph on others' formal
  certificates unchanged. Deleted, each with its home:
  - daggered criteria not formalized, settle no case -> Section 2 (already there);
  - Baumert's method formalized for cyclic groups only -> 11.5 (already there; R6 leaves 11.5 unchanged);
  - the library decides a case by a theorem about it or about a list -> 11.1 (already there);
  - a finite computation's result is a certificate Lean checks -> 11.2 and B.1 (already there);
  - programs untrusted -> 11.1 (already there);
  - the restated conventions (numbered statements, Result) -> Section 2 (already there);
  - "claims that rest on a computer search without a Lean certificate are named as such and settle no case": Section 2
    did not say "settle no case" for computed claims -> MOVED: Section 2 now says "They are named as such where they are
    made and settle no case."
- `appendix.py` (and regenerated `sections/appendix.tex`): D's intro only says how to read the table. Deleted:
  "Every statement ... that a case or a set rests on is a theorem of the library" (Section 2, 11.1); "A Result is
  formalized as printed, or in the form of the Corollary after it" (Section 2; the intro keeps "the row of a Result says
  in which form"); "A statement with a dagger is not formalized" (Section 2; keeps "the row ... says what the library
  has of it"); "Every settled or verified case is a theorem ... or about a list ..., listed with the case in cases.tsv"
  (11.1, 11.6 and the table's first row). "every set is in objects/" was found nowhere else -> MOVED to 11.6's list
  (`sections/method.tex`: "the sets (\texttt{objects})"). The tag and namespace stay, with a pointer to 11.6.
- `sections/census.tex` 10.6: "computed, not checked in Lean entry by entry: the criterion is formalized, and a program
  checked its hypotheses" -> "computed (Section 2), not checked in Lean entry by entry: a program checked the hypotheses
  of the formalized criterion". Same content, pointer added.
- Left as they are: 11.1 (home of the trust statement; already points to Section 2); 11.5 (R6); B.3's definition of
  exhaustive and of the labels (R7: B unchanged); the end matter "Use of AI" (the author's own words, kept in step with
  the release README); C.1's "computed (Section 2)" (already a pointer); the "(not formalized)" marks at statements.
- Commit: f5a1ddc6.

## R3 State of the table, one home each

### R3a History in 10.1; "case" defined once

- `sections/introduction.tex` 1.1: deleted the history (v1.2's \sourceOpen{} of \tableRows{} open; He and Wu's
  \heWuSettled{} by four criteria and constructions; our start from \openSnapshot{}; v2.0 decides
  \gordonVtwoDecidedAfterHeWu{}, \gordonSettledVtwo{} settled here too, \gordonDecidedOursFirst{} first in our
  repository; v2.0 lists \openAfterHeWu{} as open). Every item is in 10.1 (and the last in the Introduction's head).
  Replaced by one sentence: "Section 10.1 gives the history of the table up to version 2.0, against which we count."
- `sections/census.tex` 10.1: the duplicate definition of "case" (and of what the table records, which 1.1 says) became
  a reference to 1.1; kept what only 10.1 had: cases given by invariant factors, all counts are counts of cases, "a
  set" means a signed difference set. Heading "The table and conventions" -> "The table and its versions" (its
  conventions now live in 1.1 and Section 2; label `sec:gordon-table` kept).
- `sections/method.tex` 11.1: "A case of the table (Section 10.1)" -> (Section 1.1), the home of the definition.
- Commit: 7d6b63d5.

### R3b Settled / verified / not settled here, defined once (Introduction)

- `sections/introduction.tex` head: the home. MOVED in from 10.1: "and credit it to whoever stated the answer in public
  first" (settle) and the definition of "not settled here" (a case open in v2.0 that we neither settle nor verify),
  which 1.1 had as "we neither settle nor verify them"; 1.1 now just says "are not settled here".
- `sections/census.tex` 10.1: deleted its definitions of settle, verify and not settled here (all now in the
  Introduction; the pointer "(Section 11)" there added nothing). 10.4: "as in Section 10.1" -> "as in Section 1".
- `sections/method.tex` 11.1: "settled here when the answer is ours, and verified here when it is another source's set
  or published result (Section 1)" -> "settled or verified here (Section 1)".
- Left: C.4's column legend ("split as in Table 5 ...") and 11.5's "neither settled nor verified here" (R6).
- Commit: efccfd1e.

### R3c The state in 10.4, first records in C.4 and Table 16; the Introduction's short overview

- `sections/introduction.tex` head: deleted the first-record sentences (\oursFirst{} cases and \oursSetsFirst{} sets
  first in our repository; \othersFirst{} cases, \exFirstOthers{} with a set, first elsewhere). Home: Table 16 (cases and,
  new, sets columns; the two "others" counts are its column sums less our row). The headline (\openAfterHeWu{} /
  \ourRows{} / \ourExists{} / \ourNone{}) and the definitions stay.
- 1.1: the state paragraph (\sieveElsewhere{} decided elsewhere, \correctionsOpen{} by published results, \johnsonCertified{}
  by Johnson's sets, all verified; \stillOpen{} not settled here; other sources claim most of them; \unionOpen{} open in
  every source) -> one sentence: Figure 1 by group order, Section 10.4 for the state by kind of evidence. All counts
  are in Table 5.
- 1.1, sources paragraph: the list of sources stays; deleted the per-source first-record counts (cases and sets; Table
  16). "the data file gives the source for each case, and for our own records the date and commit (Section 11.6)" ->
  MOVED to C.4 (now: cases.tsv names the first public record of each case with its date; Section 11.6 also gives the
  commit of ours; cases.tsv has no commit column, 11.6's our-records.tsv has). Pointer to Table 16 kept, now naming
  cases and sets; "Where a statement ... we say so at the statement" kept.
- `sections/census.tex` 10.2: closing paragraph deleted (\ourRows{}, \ourShare\%, \ourNone{}/\ourExists{}, the other
  \sieveLeftConstructions{} = \sieveElsewhere{} + \stillOpen{}): all in the Introduction's headline, Table 5 and the sieve
  figure's caption.
- 10.3: the per-source first records of the sets (\oursSetsFirst{}, \johnsonSetsFirst{}, \proofxivASetsFirst{},
  \gokanakondaSetsFirst{}) -> pointer "Table 16 gives the first public record of these sets by source" (the new sets
  column carries every count).
- 10.4: the first-record paragraph after Table 5 (\oursFirst{}, \gokanakondaFirst{}, \johnsonFirst{}) deleted (Table
  16); the closing paragraph "Table 16 lists the public sources one by one ...; wherever one of them and our results
  both decide a case, they agree" deleted (C.4 says both). 10.4's opening now also points to Table 16 ("and Table 16 by
  source").
- `sections/tables.tex` C.4: the second list of sources ("Besides the literature and version 2.0 ..., public sources
  decide cases: ...") deleted; C.4 now refers to the sources named in 1.1. What only that list said is kept in C.4:
  Masselot's dataset covers orders at most 36; 4ndrxxs's formal proofs cover p | v, p || n, n/p <= 30; the ProofXiv
  notes, Johnson's dataset and preprints were generated with AI tools; Johnson describes his evidence in
  [johnson-method]. Table 16: a "sets" column from census.py's {stem}SetsFirst macros under a "First record" header
  (with "cases"); caption names the first records; \tabcolsep 4pt and the Evidence column narrowed to fit (no new
  overfull box; the one at "Gokanakonda [33]" was there before).
- Left: the abstract (headline and first records); the sieve figure's caption; the statement-level credits ("first public
  in his dataset") at Johnson's results; 10.4's "Lean does not check these searches, so none of these cases counts as
  settled here" (a fact about these cases).
- Commit: 28f00a86.

## R4 The 532 E cases

- No change in this version (they stay computed; Lean certificates for the cheap ones come in the next version).

## R5 10.6 in four paragraphs

- `sections/census.tex` 10.6: four `\paragraph` headings (Relative difference sets; Weighing matrices and difference
  sets; A difference set of Lander's family; Divisible design graphs). The section's opening (difference sets and
  weighing matrices are signed difference sets, the fold, CW(195,100)) stays before the first heading. No sentence
  moved, shortened or reworded.
- Floats: `\FloatBarrier` (package `placeins`, in TeX Live; added to `main.tex`) before 10.6, so Tables 7 and 8 of 10.5
  cannot land inside 10.6, and at the end of 10.6, so Table 9 stays in it. Table 9 follows its paragraph on the same
  page.
- Commit: fac2242c.

## R6 11.5

- Unchanged (the R2 and R3 edits in `sections/method.tex` are in 11.1 and 11.6 only).

## R7 Appendix B opening

- `sections/searches.tex`: the one-sentence opening -> four lines saying what each part is for: B.1 decides cases for
  the criteria, Lean checks the certificates, part of the proofs; B.2 how the sets were found, Lean checks each set; B.3
  information on the cases not settled here, settles none. B.1 got the label `app:certsearch` for the reference. The
  rest of B unchanged (including B.3's definitions of exhaustive and of the labels E and N).
- Commit: e9dd6239.

## R8 Figure 1 and Table 5

- Both stay; the prose that repeated their numbers went in R3 (1.1's state paragraph, 10.2's closing, the figure's old
  caption). What remains of those counts in prose: the Introduction's headline, the abstract, 10.4's own text (Table 6,
  the open cases' parameter sets, our searches), 10.5's opening and 11.6's count of verified cases with a Lean theorem.

## R9 Printed sets

- No change (C.2 stays in this version).

## End state

- Last build: exit 0, errors 0, undefined 0, 126 pages (125 before R7's opening; 126 at the start).
- Nothing left undone from R1 to R9. Not touched: `lean/`, `papers/P2/zenodo/`, numbered statements, printed sets.
