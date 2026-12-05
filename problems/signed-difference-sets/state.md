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
**Data release** (a second session, 2026-12-04). P2's v1.0 on Zenodo: `papers/P2/zenodo/release.py` (de65d93a) builds
it from a history-free snapshot (p2-baseline-6's files with `objects/` and `papers/P2/zenodo/`; planned tag
`signed-difference-sets/data-v1.0`); checks clean: 19,393 rows, each theorem states its row, 506 sets equal to the sets
their theorems check; `methods.tsv` (names, credits as sources: "Schneider, in preparation" for ours) and
`metadata.md` done. Next: the refuter's report (running), the user's approval, the snapshot tag, publishing.
Found: census.py reads our pushes only to 2026-11-19, so 12 of the 13 cases it calls first public in this paper were
public with the push of 2026-11-30 (`papers/P2/zenodo/late-pushes.tsv`); P2's census needs the same fix.

## Needs the user
- N36257 as a Solution, after R137.
- The v1.0 data release: the Zenodo draft is saved (DOI 10.5281/zenodo.24839500); approve `methods.tsv` and the
  README, push the snapshot tag, upload, publish, send Gordon the link.
- The round-2 changed pages: `F:\WIN_DATA\Desktop\P2-round2-changed-pages.pdf`.
- The 27 sources and the two model papers (`F:\WIN_DATA\Desktop\P2-sources-to-fetch.txt`).
- Audit row 2.3 (the PDS sentence): written at the source step, once the papers are fetched (the user, 2026-12-04).
- A public push needs a clean snapshot: the history holds third-party texts (the user: no history rewrite). Main,
  with its history, was pushed 2026-12-04 17:58.
