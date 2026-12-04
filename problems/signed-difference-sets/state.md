# State

**Focus.** P2 from draft to release, by the current plan [`papers/P2/drafts/plan.md`](papers/P2/drafts/plan.md)
(agreed with the user 2026-12-04: phase A fix, B audit wave 1, C the Introduction, D audit wave 2, E finish).
Until 2026-12-04 this file also held the history since 2026-11-09; it is in git:
`git show 017c771c:problems/signed-difference-sets/state.md`.
**Next step.** Phase A: round 2 of the clean pass, the two checks, round 3 (the stale records), the new baseline,
the v1.0 data release; then the audit's wave 1 (`papers/P2/drafts/audit-plan.md`).
**Running** (2026-12-04):
- The baseline agent (since about 18:02): the approved cases into `solutions.md` (Z111-Z115), the census class
  "formal proof elsewhere, compiled here", the new modules into the root, the root build, the axioms check, the list
  of candidate Solutions `papers/P2/drafts/baseline-candidates.md`, the numbers, the v1.0 package draft in
  `F:\WIN_DATA\Documents\Coding\sds-data-v1.0\`; log `papers/P2/drafts/baseline-log.md`. No tag before the user
  approves.
- The round-2 fix agent (since about 18:20): `papers/P2/drafts/audit/README.md` §1 and §2; log
  `papers/P2/drafts/round2-log.md`.
- The Lean agent for `thm:epattern` (since about 18:22): `General/EPattern.lean`, certificate-free and with the
  explicit alpha (the user's decision on check 2). Check 1 needs only an index row: `rem:ramified` is formalized by
  `General.pow_mul_pow_dvd_cross_ram` and `General.exists_fixed_of_ramified` (now listed under `thm:ramified`).
- COMPUTE2 (Lander, since 15:50): `scratch/lander/round2/compute2.md`, `status2.tsv`; when done, copy
  `scratch/lander/round2/` to `problems/lander-lms/scratch/lander/round2/` again.
**Lander.** Its own problem since 2026-12-04 (`problems/lander-lms`, worktree `.worktrees/lander-lms`); the reviews
R114, R133 to R136 stay here and are cited from there.
**Main.** Everything is merged into main (2026-12-04, ef1a05f5); nothing pushed.

## Needs the user
- The candidate Solutions in `papers/P2/drafts/baseline-candidates.md` (once listed), before the baseline tag.
- The v1.0 data package (once drafted): check it, publish it, send Gordon the link.
- The round-2 changed pages (once applied).
- The 27 sources and the two model papers (`F:\WIN_DATA\Desktop\P2-sources-to-fetch.txt`).
- Audit row 2.3, never decided: a sentence on the partial-difference-set targets (2 exist, 43 do not, 13 unknown).
- A public push needs a clean snapshot: the history holds third-party texts (the user: no history rewrite).
