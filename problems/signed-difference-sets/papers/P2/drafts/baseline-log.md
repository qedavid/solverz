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
