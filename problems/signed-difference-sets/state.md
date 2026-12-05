# State

**Focus.** P2 from draft to release, by the current plan [`papers/P2/drafts/plan.md`](papers/P2/drafts/plan.md)
(agreed with the user 2026-12-04: phase A fix, B audit wave 1, C the Introduction, D audit wave 2, E finish).
Until 2026-12-04 this file also held the history since 2026-11-09; it is in git:
`git show 017c771c:problems/signed-difference-sets/state.md`.
**Next step.** Phase A: round 2 of the clean pass, the two checks, round 3 (the stale records), the new baseline,
the v1.0 data release; then the audit's wave 1 (`papers/P2/drafts/audit-plan.md`).
**Running:** nothing (2026-12-05 08:55). The night is done: Johnson credits, the Introduction, audits R146 to R150 and
their fixes, the Appendix A gaps in Lean (ten general forms) with their index rows, Result 2.8 and the relative
difference set fold in Lean, the Klein3Rows generator fixed (N37218, N37219 built), the structure check, the
open-problem-3 search (no counterexample). The paper builds clean, 125 pages.
**Review IDs:** the user's other session also writes reviews here (R145, the data release). Check `git log -- reviews/R<n>.md`
before using an ID; the audit of App A's first half moved from R145 to R149.
**For the user:** `papers/P2/drafts/morning-2026-12-05.md` (items 2 to 8), one at a time.

## Needs the user
- The v1.0 data release (the second session; `papers/P2/zenodo/`, reviews R145, R151): our Solutions and 3 sets beyond
  the repository, built from the history-free snapshot 9859648a, tagged `signed-difference-sets/data-v1.0` and pushed
  2026-12-05 (only the tag). Upload the three files of `F:\WIN_DATA\Documents\Coding\sds-data-v1.0\upload\` to the
  Zenodo draft (DOI 10.5281/zenodo.24845874), publish, send Gordon the link. For P2: census.py reads our case table
  only up to 2026-11-19; `papers/P2/zenodo/our-records.tsv` has the first public records from every push.
- The round-2 changed pages: `F:\WIN_DATA\Desktop\P2-round2-changed-pages.pdf`.
- The 27 sources and the two model papers (`F:\WIN_DATA\Desktop\P2-sources-to-fetch.txt`).
- Audit row 2.3 (the PDS sentence): written at the source step, once the papers are fetched (the user, 2026-12-04).
- A public push needs a clean snapshot: the history holds third-party texts (the user: no history rewrite). Main,
  with its history, was pushed 2026-12-04 17:58.
