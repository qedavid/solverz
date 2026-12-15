# The plan to Monday: P2 sent, the Lander note prepared (2026-12-13)

Gordon (email of 2026-12-09) looks forward to P2 and would like a note on the Lander results (no abelian difference
set of order 4^t with lambda = 2 and Sylow 2-subgroup Z2 for t <= 149; none in Leung-Ma-Schmidt's family (ii) for
3 <= t <= 84). Two lines: P2 (the researcher in this worktree) and Lander (agents, overnight, in `../lander-lms`).
Decisions taken: `review-decisions.md`, last block.

## P2
1. No reply to Gordon before Monday (the user, 2026-12-13).
2. Small fixes: R156 F7.2 to F7.7 (wording), F8, F9 (Appendix D), the 7.4 lead-in (decision 1), R157 M6, X1
   (bibliography).
3. Your read (done 2026-12-13): the rework R1 to R9 of `review-decisions.md` (Figure 1 from v2.0; one home for the
   conventions, the state of the table, history and credits; 10.6 with headings; Appendix B's opening), then a
   check of the reworked text and the PDF for your second look.
4. Final state: tag `signed-difference-sets/P2-v1` set; `numbers.py`, `keycheck.py`, `method.py` and the
   Availability text name it; at it: root Lean build, size, key check, source and constant axiom scans; rebuild;
   status files (`_papers.md`, README, state, journal).
5. Zenodo v1.1 from P2-v1 (your release session): counts 19,012 settled + 252 verified, Johnson v1.2, the AI paragraph
   as in the paper, DOI 10.5281/zenodo.24943140.
6. Your approval: `P2-v1.pdf` committed with the tag on that commit; never moved after.
7. The clean snapshot of the problem folder (no history, no third-party texts), tagged P2-v1, pushed with your go;
   Zenodo v1.1 published.
8. The email to Gordon: P2-v1.pdf; one sentence on why the counts differ from 4 December (counted against his
   version 2.0 and Johnson's newest data: 19,012 of 22,325, 457 sets, 924 open everywhere); the note will follow;
   a short apology for the delay (much going on at work; this is not the author's main work).

## Lander (overnight, agents; nothing here blocks P2)
9. Record: the reviewed results (R114, R133 to R136) as claims in `../lander-lms`, the scripts they rest on as
   validated experiments; `instances.csv` filled from the round-2 table.
10. Check: a refuter on the reduction (Leung-Ma-Schmidt Thm 1.3 to one family after complementing), on the unreviewed
    round COMPUTE2, and an audit of the Lean goal `LanderLms.Goal`; you approve the statement.
11. Lean: first a feasibility plan (which criteria, how big the certificates are for t up to 149 and 84), then the
    criteria and the cases, smallest t first; every case a theorem, `lake build --wfail`, standard axioms only.
12. After P2 is sent: the note (problem, reduction, method, ranges, what Lean checks, credits), its own audit, your
    approval, to Gordon.

## Next version of P2 (not before sending)
Trim to about 100 pages and C.2 to the release; the count of cases that need the new criteria (R155 U1); the journal
route (split, Theorem 4.12 reframed, EJC's AI policy, R158 M3 to M5); Lean: (4606,3070,2046), Proposition 8.5
(Z7 x Z49), Lehmer, Klein3Rows' ten cases, E40, Johnson's Theorem A; the 27 sources (PDS reach sentence).

## Promised to Gordon (his emails of 9 and 19 November, 9 December; checked 2026-12-14)
- The JSON of our answers in his sds.json format: the 457 sets, the 18,555 cases with no set (criterion and Lean
  theorem), the 21 cases published results decide (`papers/P2/data/gordon/`; being built). Goes with the email.
- The write-up of the proofs: the paper. The corrections: in the paper (Table 6) and in the JSON.
- The note on the Lander results: after P2, before the end of December (his computer access lasts at least that long).
- The email says why the counts differ from 4 December (19,121 of 22,459 then; now 19,012 of 22,325, counted against
  his version 2.0 and Johnson's v1.2), apologizes for the delay, and announces the note.
