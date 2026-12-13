# P2: the plan to send (replaces plan.md's remaining steps; inventory of 2026-12-13)

Nothing changed since 2026-12-07 (no other session committed). The paper is done and builds clean (126 pages); what
is left is your read, a few decisions, the tag, the release and the send.

## A. Decisions (the user, one at a time)
1. **Section 7.4:** our Theorem 7.10 and Remark 7.12 stayed full statements after Johnson's Theorem 7.13 (both have
   Lean names, a table counts cases for 7.10). Accept, with a reworded lead-in (R156 F1)?
2. **Problem 3's closing clause** (rested on an unreviewed sketch) stays dropped (R156 F5)?
3. **The final tag:** a new tag `p2-baseline-9` at the final commit (recommended: 8 was already moved twice), or move 8.
4. **Publishing the repository:** the paper cites github.com/qedavid/solverz at the tag, but this branch's history
   holds third-party texts (state.md: "a public push needs a clean snapshot"). Push a clean snapshot with the tag
   (like data-v1.0), or cite only Zenodo v1.1 for Gordon's copy.
5. **Zenodo v1.0:** was it published? (v1.1 must follow it; the paper prints the v1.1 DOI 10.5281/zenodo.24943140.)

## B. Small fixes for Gordon's copy (the researcher; clear, from R156/R157)
6. Wording: "He and Wu settled" (settle is our term); "every numbered Theorem is formalized" adds "without a dagger";
   "first public record ... that we know" tidied; 1.1 points to Table 5, not Table 16; "Where such a proof ends";
   "also called a channel" (R156 F7.2 to F7.7).
7. Appendix D: the 7.4 rows in order; its opening mentions the 252 verified cases and `cases.tsv` (R156 F8, F9).
8. 7.4's lead-in (after decision 1).
9. Bibliography: Bose-Connor DOI, Baumert's chapter if checkable (R157 M6, X1).

## C. Your read
10. Read `P2-baseline8.pdf` (a fresh copy and reading guide after step 9); your changes go in.

## D. Final tag and checks (the researcher)
11. Tag the final commit (decision 3); point `numbers.py`, `keycheck.py`, `method.py` to it.
12. At the tag: root Lean build, `size.py`, `keycheck.py` (json ref and commit agree), source and constant axiom
    scans; commit the outputs, the tag on that commit; rebuild the paper; the tag never moves after sending.
13. Status files current: `_papers.md`, README, state.md, journal.md, plan.md.

## E. Release v1.1 (your Zenodo session, from the final tag)
14. `zenodo/release.py`: BASE_TAG the final tag, DOI 24943140, counts 19,012 settled + 252 verified, Johnson v1.2,
    the AI paragraph as in `sections/ai.tex`, `methods.tsv` row names as in the paper.
15. Build, check, publish v1.1 (and v1.0 first if it never was).

## F. Approval and send
16. Your approval: `P2-v1.pdf` committed, tag `signed-difference-sets/P2-v1`, `_papers.md` approved and shared.
17. The push (your go, per decision 4); the merge into main (your go).
18. The email to Gordon with P2-v1.pdf.

## G. Next version (not before sending)
Trim to about 100 pages and C.2 to the release; the count of cases that need the new criteria (R155 U1); the
journal route (split, Theorem 4.12 reframed, EJC's AI policy, R158 M3 to M5); Lean: (4606,3070,2046), Proposition 8.5
(Z7 x Z49), Lehmer, Klein3Rows' ten cases, E40, Johnson's Theorem A; the 27 sources (PDS reach sentence); Lander.
