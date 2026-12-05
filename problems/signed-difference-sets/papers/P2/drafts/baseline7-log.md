# Baseline 7: Gordon's v2.0 as the reference, the author's census decisions (log)

Brief: the researcher's of 2026-12-05 afternoon (seven decisions; data, Section 10 and Appendix C only). Times local
(`date`). Scratch: `scratch/baseline7/` (not committed).

## 2026-12-05

- 16:47 Read: `review-decisions.md` (last three sections), `baseline-log.md`, `plan.md`.
- 16:55 Work copy `scratch/baseline7/p2/` (papers/P2 without build/ and drafts/; the problem-folder roots of numbers.py,
  appendix.py, opencases.py, stats.py, crosstables.py, extract_worked.py, common.py patched to the real folder), so the
  shared worktree keeps building while the generators change. The chain at `p2-baseline-6` there gives exactly the last
  build's macros and the committed data (cases.tsv, sieve.tsv, open.tsv, typology.tsv): before-values in
  `scratch/baseline7/before-head/`.
- 17:00 Z121 committed by the researcher (61809154); the text agent's commits through 9b38ae0d synced into the copy.
- 17:05 Analysis at `p2-baseline-6` against v2.0 (`scratch/baseline7/analyse.py`): 22,325 open in v2.0, all open in
  v1.2; 19,016 of our 19,121 among them (the 105 of `gordon-0363d5b.tsv` are decided there). Of the 11 ids of
  `literature.tsv`, 10 are our Solutions (Z20: N1164, N3486, N11650; Z50: N9959, N11635; Z96: five); N1164, N3486,
  N11650 (and N44153, not ours) are decided in v2.0, so 7 leave our count for "published". The other open cases of v2.0:
  14 corrections still open there, 231 Johnson-certified, 3,064 not settled here. So at baseline 6 the new split is
  22,325 = 19,009 ours + 21 published + 231 Johnson + 3,064 not settled.
- 17:10-17:45 Generators changed in the copy:
  - `numbers.py`: `split()` (the parts of v2.0's open cases, used by every generator); macros `\openAfterHeWu` now
    v2.0's open count, `\openSnapshot` new (22,459), `\correctionsOpen` now the published ones open in v2.0 (21),
    `\correctionsVoneOpen` new (17, the old meaning), `\literatureOurs` (10), `\literatureOpen` (7); ours from `split()`.
  - `sieve.py`: ours from `split()`; elsewhere = published + Johnson; the start row "Open in version 2.0"; Z120 credited
    to a new criterion `onezero` (res:onezero, counting), Z121 to `join8`.
  - `overview.py`: ours from `split()`; a "One zero" row (Prop. res:onezero, Z120); Z121 in the join8 row; rows whose
    cases all left (exhaustion, lift) print 0 and "---".
  - `census.py`: v2.0 as the reference; the state table counts within v2.0's open cases, without the rows of He and Wu
    and of v2.0 (both are in v2.0, so they decide none of its open cases); first public records by the release's rule
    (`zenodo/our-records.tsv` at the baseline; same day: ProofXiv B before ours, ours before v2.0, ProofXiv A, Johnson,
    4ndrxxs; for our sets the sources `first_public.tsv` names, and ours); a new evidence class `written` (written proof,
    not checked here) from the new `data/census/written.tsv` (the 15 order-135 cases, Johnson's preprint
    `johnson-135`, Thms. A to D); `data/cases.tsv` gets a column `census` (ours, published, johnson, not-settled,
    decided-v2.0); the "How to attack a case" asserts dropped (`\sieveCheapShare` no longer written).
  - `existence.py`: our sets are those `split()` counts (457, was 482); first public records from `data/cases.tsv`;
    `triples.tsv` filtered (sets no longer ours move to the "elsewhere" column); the v2.0 daggers and notes only when
    there are any (none now). It now runs after census.py (latexmkrc reordered).
  - `figures.py`: the open-cases figure's fates from `split()`; the sieve figure starts at "Open in version 2.0".
  - `data/existence/credits.tsv` (the researcher's go): rows fmx, fmx-79, singer-projection (the FMX sets) and hcg-m1
    (N61), pds-rook (N170) (decided in v2.0) dropped.
- 17:15-17:25 Text (copy): `sections/census.tex` 10.1 (Gordon's table named once, `[gordon-db]`, as the researcher
  asked; v2.0 the reference; one sentence on the snapshot the work began from), 10.2 (the figure, the counts; the
  overlap table and paragraph moved to Appendix C.1; "How to attack a case" deleted), 10.3 (the (25,12,1) example is
  "the smallest set that our searches found", a case v2.0 also decides), 10.4 (the corrections against v1.2; the seven
  FMX cases open in v2.0; the 134 cases v2.0 decides of the snapshot, none counted ours), 10.5 (the written-proof
  class); `sections/tables.tex` C.1 (Table tab:overlap and the overlap paragraph, as supplementary data), C.3 (the FMX
  sentence: published, not among the new sets), C.4 (the state table within v2.0's open cases, the rows of He and Wu
  and of v2.0 gone, Masselot's evidence only searches, Johnson's written proofs, our records' rule in one clause);
  `figures/sieve.tex` caption. Built in the copy (method.tex of baseline 6): 124 pages, no warning.
- 17:30 Synced into the worktree (`scratch/baseline7/sync_back.py`: roots restored, BASELINE
  `signed-difference-sets/p2-baseline-7`), keycheck.py BASELINE_DEFAULT likewise, `data/census/SOURCES.md` (the
  reference, our records, written.tsv). Tag `signed-difference-sets/p2-baseline-7` made at HEAD 9b38ae0d (inputs as at
  6209b4ae: instances.csv, solutions.md, corrections.md, lean/, zenodo/ unchanged), the chain run in the worktree (all
  but method.py): every generated file equals the copy's but `\baselineTag`.
- 17:26 Committed 6da6e65d (the generators, the text, the data); the tag moved to it (`git tag -f`, local only); the
  chain rerun at the tag gives the same files (no diff in data/, numbers, census, sieve, existence).
- 17:28-17:30 Root build at the tag (`lean-slot.sh root baseline7`, exclusive): `lake build --wfail SignedDifferenceSets`
  completed successfully, 12,306 jobs, 107 s, the one known `info` of MaLemma.lean. `size.py` at the tag: 3,259 root files
  (3,492 tracked), no forbidden construct; `keycheck.py`: 19,162 cases' Lean statements against their keys, 0
  mismatches. `typology.py`: N58697's untracked row module Klein3Rows.Part15 added to `scratch/unbuilt/inventory.tsv`
  (the inventory knew only Part12, now in the root; before: `scratch/baseline7/inventory.before.tsv`); 3,061 open
  cases, 21 with a Lean row outside the root (was 23: N37218, N37219 are Z121; N58697 stays, in Part15).
- 17:31 Source scan (`data/method/axioms/scan.py`) at the tag: the root's closure 3,259 modules, none untracked, no
  forbidden token (comments and strings stripped); 3,492 tracked files, no hit; the one raw "sorry" is in a comment of
  the root file, as before.
- 17:32 Constant scan (`data/method/axioms/AxAll.lean`, R147 M2) through `lean-slot.sh env`: declared at 8 GB it waited
  for admission (about 9.7 GB free, so 8 GB + 4 GB reserve did not fit); stopped (`taskkill`, no Lean child yet) and
  rerun declared at 4 GB.
- 17:35-17:42 The constant scan at the tag, rerun: 3,259 modules loaded, 133,406 constants (106,820 theorems), none
  outside the namespace; the union of their axioms exactly propext, Classical.choice, Quot.sound; 0 offenders, 0 axiom,
  unsafe, opaque, extern or implemented_by constants; the three controls as expected. 7 min 35 s, nearly all of it
  page faults on the oleans of F: (cold cache: 1,700 pages/s); a sequential read of the library's oleans at 17:40
  (27 s) sped it up. `AxAll.out` and `scan.out` into `data/method/axioms/`; method.py's `AXIOM_SCAN_TAG` is
  `p2-baseline-7` (was `p2-baseline-2`), so `\axiomScanTag`, `\axiomScanModules` 3,259, `\axiomScanConstants` 133,406.
- 17:37 Committed 788a76e9 (the Section 10.4 and tab:state wording).
- 17:43-17:45 latexmk in the worktree (no other LaTeX job running): 124 pages, no warning, no undefined reference.
  Before: the same tree with the 23 files of the baseline as at 9b38ae0d (baseline 6's generators, data and Section 10
  / Appendix C text; `scratch/baseline7/make_before.sh`), built in `scratch/baseline7/before-build/`: 125 pages.
- 17:48 Table tab:methods showed two methods with 0 sets (three-valued Gauss periods, exhaustive search: all their sets
  left); existence.py drops a method row with no set credited and none found. Rebuilt: 124 pages, no warning.
  `build/P2-baseline7.pdf`.
- 17:50 Changed pages (`scratch/baseline7/changed_pages.py`: a word diff of the two PDFs' text, each word's characters
  sorted against pdftotext's glyph order, page numbers out): 1, 3, 4, 6, 20, 41, 42, 64 to 69, 71 to 73, 75, 97 to 112
  (33 pages). Left out as no change of content: 88, 90, 94, 96 (pdftotext's order of sub- and superscripts in
  Appendix A) and 113 to 118 (the Lean index, the same rows broken at other pages). `build/P2-baseline7-changed-pages.pdf`
  (pdfpages, `build/baseline7-changed.tex`).
- 17:34 (out of order) Text in the worktree: 10.4 reworded so that only 10.1 names the snapshot the work began from
  (10.4 refers to "the 134 cases of Section 10.1 that version 2.0 decides"); the FMX sentence; Table tab:state's caption
  ("cases open in version 2.0").
- 17:54 Committed 39c915a4 (existence.py, the log). The researcher's ai.tex commits (fed3c675, 23cd87e0) came in
  meanwhile, so both PDFs were rebuilt at HEAD 39c915a4 (before: HEAD with the 23 files of 9b38ae0d).
- 17:58 Final: `build/P2-baseline7.pdf` 124 pages (before 125), no warning, no undefined reference. Changed pages
  unchanged: 1 (abstract), 3, 4, 6 (Introduction: the counts), 20 (Section 4: `\plainCountsCases`), 41, 42 (Section 7:
  the statistics of the stored sets), 64 to 69 (Section 10), 71 to 73 (Section 11: the axiom scan, the size, the key
  check, the baseline commit), 75 (Section 12: a table number), 97 to 100 (Appendix B: table numbers), 101 to 112
  (Appendix C: the family table, the criteria, the new sets, their sources, the public sources).
  `build/P2-baseline7-changed-pages.pdf`, 33 pages.

## Macros, baseline 6 to baseline 7 (all: `scratch/baseline7/numbers-diff.tsv`, 288 changed, 24 new, 58 gone)

Meaning changed (the text that uses them outside census.tex and tables.tex needs its words checked):
- `\openAfterHeWu` 22,459 to 22,325: now the cases open in version 2.0 (the reference). Introduction l. 4-5 and the
  abstract l. 1-2 say "open after the work of He and Wu": should say "open in version 2.0 of the table".
- `\ourRows` 19,121 to 19,012, `\ourNone` 18,639 to 18,555, `\ourExists` 482 to 457: our cases among those open in
  v2.0, without the published FMX sets. `\ourShare` 85.1 to 85.2: of v2.0's open cases.
- `\correctionsOpen` 17 to 21: the cases v2.0 lists as open that published results decide (14 corrections, 7 FMX).
  The old meaning (v1.2) is `\correctionsVoneOpen` (17, new).
- `\sieveElsewhere` 274 to 252: only published (21) and Johnson's sets (231). Introduction l. 27-28 "by published
  results, by version 2.0 of the table or by sets of Johnson's dataset": "by version 2.0 of the table" goes.
- `\figOpenOther` 274 to 386: the cases v2.0 decides of the snapshot (134, among them 105 of our Solutions), the 21
  published and the 231 of Johnson. figures/open.tex caption "(by published results, first in version 2.0 of Gordon's
  table, or by sets of Johnson's dataset)" should read "(in version 2.0 of Gordon's table, by published results or by
  sets of Johnson's dataset)".
- `\sieveSearch` 5 to 0: the direct searches credit no case open in v2.0 (Figure fig:sieve keeps the row, no step).
- `\axiomScanTag` p2-baseline-2 to p2-baseline-7 (`\axiomScanModules` 2,933 to 3,259, `\axiomScanConstants` 114,731 to
  133,406): method.tex l. 27-29 "modules added since were checked as they were added" can go (R147 M2).
- `\exGordonSinger` 2 to 0, `\exGordonDecided` 18 to 0, `\exTriplesNewGordon` 9 to 0: no set of ours is in v2.0 any
  more; census.tex uses the new `\gordonDecidedSinger` (2).

Same meaning, new value: `\stillOpen` 3,064 to 3,061; `\othersFirst` 5,340 to 5,178; `\exFirstOthers` 430 to 406;
`\oursFirst` 13,768 to 13,834; `\oursFirstPaper` 13 to 0; `\exSets` 482 to 457; `\exTriples` 163 to 146;
`\exTriplesNew` 157 to 141; `\exStored` 480 to 455; `\exMultPop` 40 to 29; `\exMinusOne` 61 to 59; `\exJohnsenGcd` 50 to
49; `\exJohnsenRank` 10 to 9; `\exMinusOneIdentity` 16 to 15; `\solutionCount` 119 to 121; `\openClaimClaim` 1,949 to
1,934; `\openClaimReplay` 92 to 90; `\openClaimSketch` 3 to 2; `\leanRootFiles` 3,218 to 3,259; `\keyCases` 19,159 to
19,162; `\openLeanOutside` 15 to 12 (untracked 8 to 9); `\unionOpen` 933 (unchanged).

New: `\openSnapshot` 22,459; `\correctionsVoneOpen` 17; `\literatureOurs` 10; `\literatureOpen` 7;
`\literatureVtwoDecided` 3; `\literatureOpenList`, `\literatureVtwoDecidedList`; `\openClaimWritten` 15;
`\johnsonWritten` 15 (and the `Written` cells of every source); `\gordonDecidedSinger` 2.

Gone (used by no text): the state-table cells of He and Wu and of v2.0 (`\heWu...`, `\gordonVtwo...` but
`\gordonVtwoOpen`, `\gordonVtwoDecidedAfterHeWu`, `\heWuExists`, `\heWuNone`), `\sieveCheapShare`, the `\zrows`/`\lrows`
of Solutions whose cases v2.0 decides.

## For the author

- 482 to 457 sets, not 472 (decision 3a): with v2.0 as the reference, 3 of the 10 FMX sets (Z20) are decided in v2.0
  anyway, and the 18 sets v2.0 decides leave too (among them N49, the (25,12,1) of Example ex:n49, now "the smallest set
  that our searches found, a case that version 2.0 also decides"). The credits rows hcg-m1 (N61) and pds-rook (N170)
  went with them.
- The direct searches credit no case open in v2.0 (their 5 cases are decided there); Figure fig:sieve keeps the row
  without a step, and Table tab:reach shows 0 for "Exhaustion" and "Contraction, then a lift". Dropping the row is an
  option.
- Table tab:state lost the rows of He and Wu and of v2.0 (they decide no case open in v2.0); Masselot decides 5 cases
  open in v2.0 (his 16 sets are all in cases v2.0 decides).
- The first public records by the release's rule: 115 of our cases move from Johnson to ours, 13 from "this paper" to
  ours, 2 from ours to ProofXiv B (same day, 2026-11-19).
- `scratch/unbuilt/inventory.tsv` (typology's input, not committed) has a row for Klein3Rows.Part15 (N58697).
