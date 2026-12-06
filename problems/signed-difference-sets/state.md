# State

**Focus.** P2 from draft to release, by the current plan [`papers/P2/drafts/plan.md`](papers/P2/drafts/plan.md)
(agreed with the user 2026-12-04: phase A fix, B audit wave 1, C the Introduction, D audit wave 2, E finish).
Until 2026-12-04 this file also held the history since 2026-11-09; it is in git:
`git show 017c771c:problems/signed-difference-sets/state.md`.
**Next step.** Phase A: round 2 of the clean pass, the two checks, round 3 (the stale records), the new baseline,
the v1.0 data release; then the audit's wave 1 (`papers/P2/drafts/audit-plan.md`).
**Running:** nothing (2026-12-06 23:05). Tonight: the fix agenda decided (review-decisions.md), the fixes applied by fixers A and B (logs `papers/P2/drafts/fixes-log-A.md`, `-B.md`), Johnson v1.2 counted (open 924), baseline 8 tagged at 9e4451fa (local; root build 12,306 jobs, success; size, key check 0 mismatches, source scan clean; lean/ unchanged since baseline 7, so the constant scan of baseline 7 stands; its rerun was stopped by the system for low memory). The paper builds clean, 125 pages; `F:\WIN_DATA\Desktop\P2-baseline8.pdf`. Deferred to the next version: R155 U1 (the count needs the multiplier criteria scanned on every case), C.2 to the release, the Lean theorem for (4606,3070,2046), Prop 8.5 in Lean. Before: the agenda decided (review-decisions.md), baseline 7 at Gordon's version
2.0 (6da6e65d: 19,012 of 22,325 settled, 457 sets; Z120, Z121), the release's credits and rules, the Introduction and
end matter in the user's voice, Result 2.8 and the RDS fold in Lean. Evening: Section 10 got "The state of the table"
(f6a5f7e3; version 1.2 as history; pages on the desktop, `P2-section10-state.pdf`). The paper builds clean, 124 pages.
**Next:** the user's read of `P2-baseline8.pdf` on Monday morning, approval, the v1 PDF and tag, the push (tag) and the release v1.1 (the user's session), the email; then the trim (structure check), the polish, Gordon 2023 once the user has it, the user's read, the final build night, sending on Monday.
**Review IDs:** the user's other session also writes reviews here (R145, the data release). Check `git log -- reviews/R<n>.md`
before using an ID; the audit of App A's first half moved from R145 to R149.
**For the user:** the user reads `papers/P2/build/main.pdf`. Open: the printed sets to the data release at the trim
(proposed); the version 1.0 DOI of the release for the paper (the user gave the all-versions DOI 10.5281/zenodo.24845873);
the Availability paragraph (the release holds the Lean and the settled cases only).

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
