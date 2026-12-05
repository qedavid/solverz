# P2: the current plan (agreed with the user 2026-12-04 evening)

The one plan from now to release; it supersedes the roadmap's old steps and `handoff.md`'s list. Rule: nothing is
audited before it is fixed. **You** marks the user's steps; the researcher stops there and asks in a dialog.
Status: `[ ]` open · `[~]` running · `[x]` done (with the commit).

## Running
- [~] The baseline agent (since about 18:05): the ten approved cases and N31416 into `solutions.md`; Johnson's 70 and
  4ndrxxs' 21 into the class "formal proof elsewhere, compiled here"; the new modules into the root, the root build,
  the axioms check; `drafts/baseline-candidates.md` (about 22 cases for approval); the numbers regenerated; the
  sentences that change with the baseline proposed (not applied); the v1.0 package draft in
  `F:\WIN_DATA\Documents\Coding\sds-data-v1.0\`. No tag, nothing published.
- [~] COMPUTE2 (Lander, the whole family to t = 20); its output goes to `problems/lander-lms`, not to P2.

## Phase A: fix
1. [x] Round 2 of the clean pass (done 18:45, `drafts/round2-log.md`; pages to the user; row 2.3 waits for the sources; row 2.1
   done (clauses 1, 3, 5 written; 2 and 4 dropped; `drafts/row21-log.md`); 1.21 folded into the audit's O4): the text fixes of `drafts/audit/README.md` §1 (1.1 to 1.23) and the decided
   content of §2 not yet written, applied by an agent and checked by the researcher; the researcher's line-by-line
   read of Appendices B and C (1.21). Then the changed pages to **you**.
2. [x] The two checks (2026-12-04, d909b2bb, c5944ed6): `rem:ramified` is formalized (`General.pow_mul_pow_dvd_cross_ram`,
   `General.exists_fixed_of_ramified`, listed under `thm:ramified`): it gets its own index row after round 2;
   `thm:epattern`: the user chose to close the gap in Lean (agent since 18:22, `General/EPattern.lean`). Was: the remark after Theorem 7.12 (`rem:ramified`: in Lean, then its index row; else a mark);
   Theorem A.x (`thm:epattern`) against Lean (a dagger or a narrower statement if Lean has less).
3. [x] Round 3: the 24 stale record entries (`drafts/audit/README.md` §8): f44f4f36, 4cdbc76b, 762624fb, 5087cb34.
4. [x] The baseline: `p2-baseline-5` (9f78a88d, 118 Solutions) and `p2-baseline-6` (c4440e23, Z119 and row 2.1;
   19,121 settled). Was: **you** approved 23 of the 24 candidates (N36257 after review R137, running); the agent sets
   the tag `p2-baseline-5` and applies the sentences (since 19:46). Was: **you** approve the candidate Solutions; then the tag, the numbers regenerate, the researcher
   applies the sentences that change with it.
5. [ ] The v1.0 data release: **you** check the package, publish it and send Gordon the link.
   Optional, any time: the two small Lean results (Hollon-Rangaswamy-Setlur `rem:pds`; the fold of relative difference
   sets in Section 10.6), which remove a dagger and a "not formalized".

## Phase B: audit, wave 1 (`drafts/audit-plan.md`)
6. [~] Done 2026-12-04: F1 (R141), F2 (R138), F3 (R142), F4 (R143), F5 (R139), O1 (R140); fixes applied by an agent
   (R144 on R140's lead). After the reset (01:50): F6, F7. Was: Started 20:41 (the user's go): F2 Sec 7 (R138, done), F5 Sec 9 (R139), O1 Sec 2+3 (R140); F1 Sec 4 (R141,
   since 20:58). Next: F3 Sec 8, F4 Sec 5+6, F6 and F7 App A. The follow-up tag p2-baseline-6 (Z119, row 2.1) since 20:58. Was: F1 Sec 4, F2 Sec 7, F3 Sec 8, F4 Sec 5+6, F5 Sec 9, F6 and F7 App A (Fable, in this order, two at once);
   O1 Sec 2+3 (Opus xhigh). Each a Review from R137, ranked findings, edits nothing.
7. [ ] The findings with **you**, part by part; the researcher applies what is agreed.

## Phase C: the Introduction
8. [ ] Introduction, abstract, title, end matter: planned with **you**, written by an agent (handoff item 7 lists
   what it takes back).

## Phase D: audit, wave 2
9. [ ] F8 Introduction (Fable); O2 Sec 10+12, O3 Sec 11 + App D, O4 App B+C (Opus xhigh); the findings with **you**.

## Phase E: finish
9b. [ ] A cheap structure check (one Opus agent, the user's idea 2026-12-05): P2 against similar papers on disk
   (chosen with the user first): how much navigation and connecting text the sections need, whether more belongs in
   an appendix, and whether the split between body and appendices is normal for such a paper.
10. [ ] The trim (with `drafts/structure-check.md`'s list; C.5 into 10.6 'Gordon's other tables') to about 100 pages (Section 4's three blocks decided here with **you**; no statement changes).
11. [ ] The polish with the two model papers (Leung-Schmidt 2016, Nelson-Swartz 2025); **you** read the whole paper.
12. [ ] The source comparison once **you** have fetched the 27 sources (`F:\WIN_DATA\Desktop\P2-sources-to-fetch.txt`).
13. [ ] The final night: clean timed full build, axioms scan, `size.py`, `keycheck.py`.
14. [ ] **You** approve; release: version PDF and tag, arXiv endorser, Gordon first, venue, contacts, archive, push,
    merge.

## Later, after P2 is with Gordon
`drafts/open-items.md` ("Later"): Theorem A's last case (N9542), Z7 x Z49 (C112), E38, Klein3Rows 11-14, C113 step 2, C115,
MFGRows, the cyclotomic congruences, the Bose family, McFarland's M'. Lander: `problems/lander-lms` (goal audit,
claims, Lean, maybe a note).
