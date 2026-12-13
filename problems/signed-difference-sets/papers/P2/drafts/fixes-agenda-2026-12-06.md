# Fix agenda after the last audits (2026-12-06)

From R152 (Sections 10, 12), R153 (Appendices B, C), R154 (claims and consistency), R155 (the referee's read). All
FLAWED, nothing mathematical refuted; every recomputed number, set and Lean statement holds. IDs below are the
reports' finding IDs.

## Decisions for the user (one at a time)

1. **What "settled here" means.** The definition "a formalized theorem decides it" also covers the 252 cases decided
   elsewhere (all Lean-checked here) and 128 of version 2.0's 134; Tables 5 and 15 count "not settled here" as 3,061
   and 3,292. Choose one meaning and use it everywhere (R152 F1, R153 F1, R154 instances).
2. **"New" sets and first records.** Ours was the first public record for 51 of the 457 sets and 13,834 of the 19,012
   cases (Johnson 394 sets first; Gokanakonda 2,966 and Johnson 2,156 cases first). Say so in Section 10; rename 10.3
   and Appendix C's "new" headings (R152 F2, R148 O1, R154).
3. **Availability and the release.** The v1.0 release holds the Lean, the sets and `cases.csv`, from baseline 6
   (19,121 / 482); the paper is baseline 7 (19,012 / 457). The baseline-7 tag is not pushed. Options: cite v1.0 for
   what it holds and the repository tag for the rest, or a release v1.1 from the final baseline (the other session's
   work). Pushing the tag needs the user's go (R154 F1; R155: the printed TODO).
4. **Johnson's dataset version.** The counts use v1.1, the bibliography cites v1.2 (4 December), which decides 9 of the
   933 open cases (924). Count with v1.2 (a census refresh) or cite v1.1 (R154 F11).
5. **The AI statement.** For Gordon's copy nothing must change. For a journal: EJC requires that AI-found proofs are
   rewritten by the authors; Elsevier and Springer Nature want a responsibility sentence. Optional now: name models and
   versions, say what the author checked, "separate AI agents" (R155 W1, R154 F6).
6. **Cuts toward about 100 pages.** R155 L1 to L6 (about 8 pages; L1 alone 5.3: thirteen Appendix A statements that settle
   at most 8 cases each move to a supplementary note), C.2 out, the set listings and the Lean index to the release
   (`structure-check.md`).
7. **Optional, cheap Lean theorem.** (4606,3070,2046) dies on a bound checkable by hand (no bounded vector reaches sum
   3070 and square sum 29,668); today it rests on a search (R153 F3).

## Credits to add (clear; wording with the user only where noted)

- Bose and Connor 1952 for the RDS 469 exclusions, in every group (R152 F5).
- Delsarte, Goethals and Seidel 1971 for the three one-zero cases of Table 6 (R152 F4).
- He, Chen and Ge Thm 4.1 named in Table 14 (R153 F12); ProofXiv note A at Thm 9.7(a) (R154 F4).
- Section 1.4: others certified cases formally before (Masselot's SAT proofs, 4ndrxxs, Johnson, the ProofXiv notes)
  (R155 O1).
- "Found independently" (13 credit lines) becomes "also in [x]", said once in 1.1 (R155 U3); the "2c in place of c"
  principle is classical for weighing matrices (R155 U5); Johnson's preprints in C.4 and Table 15 (R154 F8).

## Fixes by the researcher (mechanical; listed in the reports)

- Wrong numbers or sentences: R152 F3 (142), F6 (two primes), R153 F2 (20 cases), R154 F2 ("every criterion ... every
  group": four daggers, Baumert cyclic only), R154 F9 (the final tag must hold the current outputs: at the final build).
- Overclaims: R152 F7 (mark computed results), R153 F5 (label E's review is an AI review; counts), F6 (q up to 10^5),
  F7 (one search for all criteria).
- Unclear and minor: R152 F8 to F16, R153 F4, F8 to F11, R154 F3, F5, F7, F10, F12, F13, R155 U2, U4, M1 to M6.
- A new count for the "why it matters" sentence: cases that need a new criterion rather than the classical theory
  carried over (R155 U1).
