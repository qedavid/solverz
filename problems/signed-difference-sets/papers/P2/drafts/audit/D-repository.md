# Audit D: the repository side (main session, 2026-12-03)

What lies around in git and on disk, apart from the paper's text. Facts as of 2026-12-03 01:00.

## Git

| Point | State | What it needs |
|---|---|---|
| Branch `solve/signed-difference-sets` (the worktree) | 151 commits ahead of `origin`; last push 3a39ca8c on 2026-11-30 | a push is the user's decision (release, §4 of the roadmap) |
| Main checkout (`main`) | 2 commits ahead of `origin/main`; uncommitted: `lakefile.toml`, `problems/active.md`, `problems/candidates.md`, `problems/problems.md`; untracked `problems/circulant-weighing-matrices/` | the setup of another problem, left uncommitted; outside P2; the user decides (commit, or leave until P2 is out) |
| Merge of the branch into `main` | not done since b6867622 | the user's decision, at release |
| Tags | baseline of the paper's numbers: `signed-difference-sets/p2-baseline-4`; frozen old draft: `signed-difference-sets/P2-pre-fix` | a new baseline tag is item 6 |
| Untracked files in the worktree | 314 paths, 1,469 Lean files (generated case files: `TanJoinRows`, `CycRows`, `CosetRowsI25`, `Klein3Rows`, `ImageRows`, `RigidRows`, `RMRows`, `FibreQuotRows`, `MFRows/Part05`, `MFGRows`, `Z4Z2JoinRows/N*`, `TomographyLatRows`, `Tests`, ...); 7 solver files (`solver/imagepack.py`, `mfg_tests.py`, `src/bin/x_a7_coset.rs`, `x_ma_tower*.rs`, `x_modq_split.rs`) | decide per folder before the archive: commit (if a counted case or a recorded experiment rests on it) or delete; recorded earlier as "1,290 untracked Lean files before the archive", now more |

## Lean library

| Point | State |
|---|---|
| Files outside the library root | 112 (`\leanOutsideFiles`); for 52 cases not settled here a Lean file exists that the root does not import (`\openLeanOutside`) |
| Builds owed (paused 2026-12-02) | `TomographyQuotRows.N36257` (killed by the RAM watchdog, rerun), `QuotSplitRows.Part30`, `MFGRows` 10, 09, 03, then the axioms scan `ax_batch2.out`; the 17 rows of `TomographyLatRows` (E38) were never built |
| One timed build of the whole library | not done (item 9, the final night) |

## Claims, Solutions, experiments

| Point | State |
|---|---|
| Claims | 115 files. Proved but not, or not fully, in Lean: C12 (the infinite family, Corollary† `rem:nl`; "known, not in Lean"), C111 (local and global conditions; a computation, no Lean), C112 (Z7 x Z49), C113 (E-pattern: the theorem and 4 cases in Lean, 23 cases need a second checker), C114 (signed Lehmer), C115 (non-cyclic extension). Stale record: `claims/C30.md` carries two status lines, an old "proved (paper proof)" and the current "verified (2026-11-27)"; `claims/C12.md` also has two. |
| Solutions pending the user | `claims/C113.md` says its four cases N16674, N16721, N41357, N61286 are settled in Lean with "Solutions pending the user"; to check against the ten approved cases of item 6 |
| `solutions.md` | 110 rows; ten approved cases are not entered yet (needs `Batch11.lean`'s axioms check and a root build: item 6) |
| 4ndrxxs' 21 cases | review R130 SURVIVES; not yet in their census class (item 6) |
| E26 (the pool) | stopped with two Q2 cases left; `runs.tsv` committed as of the pause |
| Results only in `scratch/` (git-ignored) | the agent's report on He and Wu's count (`scratch/hewu3/`; its conclusion is in the handoff and in commit 58bc2981); the page cut-outs sent to the user (`papers/P2/build/item1`, `item3`, `item4`, `sections-pdf`) |

## Third-party material

| Point | State |
|---|---|
| Paper texts and PDFs | in `scratch/` only (git-ignored); copyrighted texts that entered git history earlier stay there by the user's decision (no rewrite of history) |
| Sources to fetch | `papers/P2/drafts/item5-sources.md` (17 first, then the credit-only group); `tan26` has no source in the bibliography |
