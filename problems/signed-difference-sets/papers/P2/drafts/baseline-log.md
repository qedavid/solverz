# The new baseline (handoff item 6): log

Work list: the researcher's brief of 2026-12-04 (steps 1 to 5, then the data package draft). Scripts and outputs in
`scratch/baseline5/` (not committed). Times are local (`date`).

## 2026-12-04

- 18:00 Read: `CLAUDE.md`, `state.md` (top), `handoff.md` items 1 to 6, `review-decisions.md` (last three sections),
  `solutions.md`, `_papers.md`, the problem's `README.md`, `NOTICE.md`, `audit/README.md`, R129, R132.
- 18:05 Before-values: the generated macros of the last build (`build/*.tex`, 2026-12-03 22:26, baseline tag
  `p2-baseline-4`) copied to `scratch/baseline5/before/`.
- 18:08 Root closure: 3,448 committed modules, 3,113 in the root's import closure, 336 committed modules outside
  (`scratch/baseline5/closure.py`, `outside.txt`); `lake build --no-build` on them: 97 built, 239 not
  (`classify.py`, `classify.tsv`: built or not, sorry-free, the cases each names).
- 18:10 Lane 1 started (`scratch/baseline5/lane.sh queue1.txt`, through `lean-slot.sh build`, one at a time, a time cap
  per module): the cheap unbuilt modules (tests, nine CosetRows parts, MaDividedRows.N19445, MaEPatternFullRows.Part01
  (N341), KleinJoinRows 07, 08, TomographyQuotRows N31779, N32195, N32196).
- 18:14 Step 1 committed (dc046e9a): Z111-Z115 in `solutions.md` (ledger and family table), 11 rows settled in
  `instances.csv`, N28227 out of `johnson_certified.tsv` (Johnson v1.1 has a verified set for it, 2026-11-29: his is
  the first public record; the note of 2026-12-01 "first public record ours" was wrong), FMX notes of Z20, Z50, Z96
  (Johnson's counts there 159 and 227, FMX 2016 for 2 and 5 rows), journal line, README range.
- 18:18 Step 2 committed (3987ea85): `data/census/compiled.tsv` (91 cases: Johnson 70 by R131, 4ndrxxs 21 by R130),
  census.py's sub-class macros (`\openClaimLeanCompiled`, `\openClaimLeanNotCompiled`, `\johnsonOpenLeanCompiled`,
  `\fourndrxxsOpenLeanCompiled`, `\compiledCases`, `\compiledOurs`) and the column `compiled_here` of `data/cases.tsv`.
  Tested at the old baseline: 91 compiled, 0 not.
- 18:15-18:22 Lane 1: built Tests.ChannelJoin (42 s), Tests.OneZero (65 s), CosetRows.Part83 (178 s),
  CosetRows.Part89 (188 s); CosetRows.Part72 killed by the RAM watchdog at 8.5 GB (3.9 GB free). Lane 2 (admission cap
  20 min) continues with the rest of the queue (`queue2.txt`).
- 18:23-18:24 Root build 1 (`lean-slot.sh root`): 97 built modules outside the closure plus lane 1's four imported;
  `lake build --wfail SignedDifferenceSets`: Build completed successfully (12,261 jobs), 85 s, peak 2.74 GB, no
  warning (one `info` of MaLemma.lean, as before). Log: `scratch/baseline5/root-build-1.log`.
- 18:25-18:31 Precedence fix (eae06b63): taking N28227 out of `johnson_certified.tsv` changed the numbers at the old
  baseline (it came back among the open cases) in every build of the shared worktree; instead the list keeps it and
  `numbers.johnson_certified()` (and census.py) skip a certified case that is a Solution of ours at the baseline. The
  generator chain at `p2-baseline-4` gives the old numbers again (232, 3,098, 91); `data/cases.tsv` regenerated (step 2's
  column).
- 18:32-18:46 Lane 2: CosetRows Part90 built (418 s, 7.4 GB), Part92 built (459 s, 7.4 GB), Part91 killed by the
  watchdog (7.4 GB used, 4.0 GB free). Stopped to let the axioms check in. Lane 3 (wait cap 15 min) from 18:48:
  MaEPatternFullRows.Part01 (N341) FAILED to compile (`Expected type must not contain metavariables` at l. 139 and
  162, plus long-line warnings): a generator fault, left out. Lane 3 goes on with KleinJoinRows 07, 08, CosetRows
  93, 94, 15, 91, 72, MaDividedRows.N19445, TomographyQuotRows N32195, N32196, N31779.
- 18:46-18:52 Axioms (`scratch/baseline5/Axioms.lean`, through `lean-slot.sh env`; the first run's output was cut at
  80 lines by linter warnings of a `first | exact` fallback, rewritten): all 27 case-settling theorems of the new
  modules (24 candidates, N31416, and the duplicates N11536, N59686) and their plain key statements typecheck, each
  with only `propext, Classical.choice, Quot.sound`; also the headline theorems of C116, C117, C118, C111 (a), C119.
  `Axioms2.out`. No `sorry`, `axiom`, `native_decide`, `implemented_by`, `extern` in any committed module.
- 18:52 Step 3 committed (29135ba4): the root with 101 more modules.
- 18:53 Step 4: `drafts/baseline-candidates.md`, 24 cases (Klein3Rows 14, QuotSplitRows.Part30 7, RigidRows 2,
  TomographyQuotRows.N36257 1), not entered anywhere.
- Step 5 (preview, nothing of it committed): the paper's generators read the data from the baseline tag, and some
  inputs from the working tree; the new tag may not be made here, and the shared worktree must keep building at
  `p2-baseline-4` (another agent edits and builds the text). So the new baseline was previewed in a throwaway git
  repository (`scratch/baseline5/preview/`: HEAD's problem folder plus the prepared data, tagged there as
  `signed-difference-sets/p2-baseline-5`; the project's object store as an alternate, read only). Needed for the new
  baseline, prepared in `scratch/baseline5/tagtime/` (files and `tagtime.patch`): `numbers.py` BASELINE and
  `data/method/keycheck.py` BASELINE_DEFAULT; N28227's set in `data/existence/` (structure.tsv from A8's
  `structure.py`, methods.tsv, first_public.tsv `johnson`, triples.tsv from `triples.py`; prime_detail.tsv
  unchanged); `data/census/lists.tsv` without N31416 (census.py asserts its lists are open); sieve.py and
  overview.py: Z111 pds, Z112 a new criterion `epattern` (thm:epattern, Appendix rows of §4), Z113 contracted,
  Z114 join4, Z115 a new criterion `johnsonA` (thm:johnsonA, §7 main rows). Then size.py and keycheck.py at the tag
  (keycheck: 19,135 cases, 0 mismatches; size: 3,214 root files, forbidden 0), the whole latexmkrc chain and latexmk:
  `main.pdf` 114 pages, no error, one undefined reference (`fig:open`, as before). Macro diff:
  `scratch/baseline5/numbers-diff.tsv` (110 changed).
- 18:50-18:58 Lane 3: KleinJoinRows Part07 and Part08 killed by the watchdog (8.1 and 8.5 GB, under 4 GB free);
  stopped there: the rest of the queue (CosetRows 93, 94, 15, 91, 72, MaDividedRows.N19445, TomographyQuotRows N31779,
  N32195, N32196) are unbuilt duplicates of settled cases with peaks near 8 GB, which do not fit beside the work
  running now (about 11 GB free); they stay outside the root.
- 18:58-18:59 Root build 2 with CosetRows Part90 and Part92 (built by lane 2): passed, 12,263 jobs, 65 s; their two
  theorems standard axioms (`Axioms4.lean`). Committed (9b7e57e6). Root closure now 3,216 modules; 233 committed
  modules stay outside.
- 19:02 Root build 3 with General.EPattern and Tests.GeneralEPattern (committed at 18:49 in c5944ed6, after the
  survey; built, sorry-free): passed, 12,265 jobs, 30 s; `General.ma_exists_epattern` standard axioms. Committed
  (9633fc2e). Root closure now 3,218 modules; 233 committed modules stay outside.

## Step 5: what changes in the text with the baseline (not edited here)

Headline numbers, `p2-baseline-4` to the preview: `\ourRows` 19,086 to 19,097; `\ourNone` 18,605 to 18,615;
`\ourExists` 481 to 482; `\openAfterHeWu` 22,459 (unchanged); `\stillOpen` 3,098 to 3,088; `\solutionCount` 110 to
115; `\johnsonCertified` 232 to 231; `\sieveElsewhere` 275 to 274; `\openClaimLean` 91 to 89 (all 89 compiled here);
`\unionOpen` 934 (unchanged); `\tableExists` 650 to 651, `\tableNone` 66,563 to 66,573; `\buildHours` 81 to 108;
`\leanRootFiles` 2,948 to 3,214 (3,216 after root build 2); `\theoremACases` 15 to 14; `\openRuleFires` 3 to 0;
`\openLeanOutside` 52 to 47 (stale, see 4). All 110: `scratch/baseline5/numbers-diff.tsv`.

1. `sections/census.tex` l. 141-142: "\openClaimLean{} of them have a formal proof of nonexistence, which we have not
   compiled," becomes "\openClaimLean{} of them have a formal proof of nonexistence, which we have compiled in its
   author's environment," (`\openClaimLeanCompiled` = `\openClaimLean` = 89; if they ever differ, name both).
2. `sections/tables.tex` l. 45-46: "(\emph{checked here}: by a program of ours; we did not compile the formal proofs of
   other sources)" becomes "(\emph{checked here}: by a program of ours; the formal proofs of other sources for the
   cases of Section~\ref{sec:open} we compiled in their authors' environments)".
3. `sections/method.tex` l. 129-130: "We have not compiled the formal proofs or run the scripts of other sources for
   cases of Section~\ref{sec:open}." becomes "For the \openClaimLeanCompiled{} cases of Section~\ref{sec:open} with a
   formal proof in another source, we compiled that proof in its author's environment (Johnson's~\cite{johnson-sds}
   with a Lean derivation of our statement, 4ndrxxs'~\cite{4ndrxxs} with the last step to our definition checked by
   reading); they are not counted as settled here. We have not run the scripts of other sources."
4. `sections/method.tex` l. 128: "For \openLeanOutside{} cases of Section~\ref{sec:open} a Lean file exists that the
   library root does not import." `\openLeanOutside` comes from `data/open/typology.tsv` (the inventory of
   2026-11-28) and prints 47 at the new baseline, but 24 of those are now proved in the root
   (`baseline-candidates.md`): 23 remain outside. If the 24 are approved before the tag, keep the sentence and rerun
   `data/open/typology.py` with the root's closure (23); if not: "For 24 cases of Section~\ref{sec:open} the library
   root holds a proof that awaits approval as a Solution, and for \openLeanOutside{} more a Lean file exists that the
   root does not import."
5. `sections/method.tex` l. 125-126, "nor are the cases that Theorem~\ref{thm:johnsonA} decides only together with an
   orbit search that is not formalized.": true as it stands; optionally add "(for $(341,21,1)$ in
   $\mathbb{Z}_{341}$ the search is formalized and the case is settled here)". If the Klein3Rows candidates are
   approved, N33766 and N33768 are settled by the order-8 join, and N9542 is the only case left to Theorem A's search.
6. Generated, not text: the criteria table gets two rows from overview.py (my wording, to check): "Normal form along
   $P$" (thm:epattern, Appendix rows of §4, Z112) and "Johnson's size condition" (thm:johnsonA, §7 rows, Z115). The
   credits table has no row for N28227: it needs a bibliography entry for Kovaľ's construction (audit part 5), then a
   row in `data/existence/credits.tsv`.

At the tag (researcher): apply `scratch/baseline5/tagtime/` (`tagtime.patch`; the files in `tagtime/b/` laid over the
problem folder), commit, tag that commit with the name in `numbers.py` (`signed-difference-sets/p2-baseline-5` in the
patch), then rerun `data/method/size.py` and `keycheck.py` (they record the tag), commit their JSON, and build.
`appendix.py` (not in latexmkrc) gives an unchanged `sections/appendix.tex` at the new baseline (preview).

## Part 2: the data package draft

`F:\WIN_DATA\Documents\Coding\sds-data-v1.0\` (outside the repository; 63 MB, 3,760 files; nothing published):
`README.md` (placeholders `<TAG>`, `<DATE>`), `NOTICE.md`, `LICENSE` (Apache-2.0), `LICENSE-CC-BY-4.0.txt`,
`lakefile.toml`, `lean-toolchain`, `lake-manifest.json` (the repository's, renamed package), `SignedDifferenceSets.lean`
and `SignedDifferenceSets/` (the root's closure, 3,218 modules, with `JohnsonSets/NOTICE.md`), `data/cases.csv` (70,543
rows, from the preview's regenerated `data/cases.tsv`; `scratch/baseline5/package/make_cases.py`), `data/objects/`
(the 532 committed objects and `_objects.md`). Not built there (a standalone build needs the Mathlib download).

## 2026-12-04 evening: the baseline finished (the researcher's brief of 19:45)

- 19:46 Step 1 (e4705320): the 23 approved candidates as Z116 (order-8 join, C90, 14), Z117 (mod-q split, C55, 7),
  Z118 (rigid image without lift, C54, 2); N36257 left out (refuter first).
- 19:50 Step 2 (bb022e87): C116 (only N9542 left to the pruning search), C113's status, open-items.md, plan.md, and
  P2's Limitations (one case left, (198,150,50); (341,21,1) settled with a formalized search). No other passage of
  the paper counted Theorem A's cases.
- 19:57 Step 3 (9f78a88d, tagged `signed-difference-sets/p2-baseline-5`, local): the tag-time files with the 23 (lists.tsv
  without N31416, N33765, N33766, N33768; sieve.py and overview.py with Z116-Z118; the two new criteria rows named as
  the paper names the statements: "Normal form along $P$" for thm:epattern, "Johnson's theorem" for thm:johnsonA).
  Previewed first in a throwaway repository. size.py, keycheck.py at the tag (1aacd6cf): 3,218 root files, 19,158
  cases, 0 mismatches.
- 20:11 Step 4 (1fc9cacd): sentences 1 to 3 in census.tex, tables.tex, method.tex; typology.py skips the modules the
  root imports (`\openLeanOutside` 23 at the tag, so sentence 4 stands as written); Kovaľ in refs.bib (author, title,
  Zenodo DOI from Johnson's v1.1 ATTRIBUTION.md; the date 7 October 2026 from R129; no version number known) and the
  credits row for N28227. The worktree's latexmk failed on another agent's uncommitted edit (`\plainCountsCases`,
  characters.tex l. 300, undefined until its experiment E39 writes it), so the PDF was built from HEAD plus this
  step's files in a throwaway repository: 114 pages, no error, one undefined reference (`fig:open`, as before);
  `build/P2-baseline5.pdf`, changed pages `build/P2-baseline5-changed-pages.pdf`. Its regenerated data equal the
  worktree's.
- 20:13 Step 5: the package regenerated from the tag (`F:\WIN_DATA\Documents\Coding\sds-data-v1.0\`).
- 20:14 Step 6 (76c4857a): the problem README's status and build size, `_papers.md` P2 row.
