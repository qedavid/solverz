# State

**Focus.** P2 from draft to release, by the current plan [`papers/P2/drafts/plan.md`](papers/P2/drafts/plan.md)
(agreed with the user 2026-12-04: phase A fix, B audit wave 1, C the Introduction, D audit wave 2, E finish).
Until 2026-12-04 this file also held the history since 2026-11-09; it is in git:
`git show 017c771c:problems/signed-difference-sets/state.md`.
**Next step.** Phase A: round 2 of the clean pass, the two checks, round 3 (the stale records), the new baseline,
the v1.0 data release; then the audit's wave 1 (`papers/P2/drafts/audit-plan.md`).
**Running** (night of 2026-12-05): audit O3 (Section 11, App D, `reviews/R147.md`); the fix agent for R149 (App A first
half), R146 (second half) and R148 (the Introduction), log `papers/P2/drafts/audit2-fixes-log.md`. Done tonight: the
Johnson credits (`drafts/johnson-credits-log.md`), the Introduction (baf0b8f6), audits R146, R148, R149, Z120.
**Night queue (the user, 03:45):** now only light work (15% usage left until 06:50): the Lean agent (App A gaps) and
refuter R150 (Prop 'levels', R149 U1). After 06:50, at most 3 agents: (1) two small Lean results (Hollon-Rangaswamy-
Setlur, Result 2.8; the relative difference set fold, Section 10.6), (3) the Klein3Rows 11-14 generator fault and its
11 cases, (4) a counterexample search for open problem 3 (Ma-Schmidt with coefficients in {0, +-1}). A timer wakes
the main session at 06:51.
**Review IDs:** the user's other session also writes reviews here (R145, the data release). Check `git log -- reviews/R<n>.md`
before using an ID; the audit of App A's first half moved from R145 to R149.
**Morning, with the user:** the Introduction; the findings of F6, F7, O3; the user's eight points on Sections 9 to 11.
Finished this evening: the baseline agent (Z111-Z115, the census class
"compiled here", the root with 107 more modules, three root builds `--wfail`, axioms clean, 24 candidates in
`papers/P2/drafts/baseline-candidates.md`, the previewed numbers, the tag patch `scratch/baseline5/tagtime/`, the
v1.0 package draft in `F:\WIN_DATA\Documents\Coding\sds-data-v1.0\`; log `papers/P2/drafts/baseline-log.md`);
round 2 (`papers/P2/drafts/round2-log.md`; changed pages on the user's desktop); the E-pattern Lean
(`General.ma_exists_epattern`, c5944ed6) and both checks in the index (d909b2bb); COMPUTE2 (Lander, recorded in
`problems/lander-lms`).
**Lander.** Its own problem since 2026-12-04 (`problems/lander-lms`, worktree `.worktrees/lander-lms`); the reviews
R114, R133 to R136 stay here and are cited from there.
**Main.** Everything is merged into main (2026-12-04, ef1a05f5), pushed 2026-12-04 17:58; the solve branch was
pushed 2026-11-30 (3a39ca8c).
**Data release** (a second session, 2026-12-04/05). P2's v1.0 on Zenodo, built by `papers/P2/zenodo/release.py` from a
history-free snapshot (p2-baseline-6's files with `objects/`, `papers/P2/zenodo/` and Johnson's corrected notice; planned
tag `signed-difference-sets/data-v1.0`). Refuter R145 then R151: statements, sets, package, counts SURVIVE; the credits
(as P2 states them), the references (one list, checked both ways) and our first public records (`ours.py`: the first push
whose state has the answer in the case table or in a Lean theorem of any name without hypotheses; ProofXiv B first on
2026-11-19) fixed through 63bc8eea. Scope (the user, 2026-12-05): only what P2 counts as settled here (our Solutions,
19,121 cases) and the 3 sets beyond the repository; the zip holds only the 2,660 modules these need, under a generated
root in lean/ (checked with lake env lean); the paper's title is not named. Candidate: snapshot ea3f4855,
`F:\WIN_DATA\Documents\Coding\sds-data-v1.0\`.
Next: the user's approval, the tag, publishing. For P2: census.py reads our case table only up to 2026-11-19, so its
first public records miss Lean theorems and later pushes; `papers/P2/zenodo/our-records.tsv` has them (115 cases
move from Johnson to us, R145/R151); and its same-day order puts us before ProofXiv B, whose page says 00:23 UTC.

## Needs the user
- N36257 as a Solution, after R137.
- The v1.0 data release: the Zenodo draft is saved (DOI 10.5281/zenodo.24839500); approve `methods.tsv` and the
  README, push the snapshot tag, upload, publish, send Gordon the link.
- The round-2 changed pages: `F:\WIN_DATA\Desktop\P2-round2-changed-pages.pdf`.
- The 27 sources and the two model papers (`F:\WIN_DATA\Desktop\P2-sources-to-fetch.txt`).
- Audit row 2.3 (the PDS sentence): written at the source step, once the papers are fetched (the user, 2026-12-04).
- A public push needs a clean snapshot: the history holds third-party texts (the user: no history rewrite). Main,
  with its history, was pushed 2026-12-04 17:58.
