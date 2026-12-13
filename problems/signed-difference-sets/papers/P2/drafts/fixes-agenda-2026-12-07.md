# Fix agenda before sending (2026-12-07)

From the night's audits of the fixes (R156: fixer A's part; R157: fixer B's part and the Johnson v1.2 recount) and the
final peer review (R158). Nothing mathematical refuted; R158: the mathematics SURVIVES, fit to send to Gordon after
the "must" items. Baseline 8 is complete at 81cd37d0 (root build, key check, source scan, constant scan: all clean).
Once the paper is sent, the tag stays where it is (R158).

## Must, before sending (R158's list)

1. **DOI placeholder.** "[TODO: Zenodo DOI ...]" prints on p. 75 and p. 120 and names version 1.0; it becomes the v1.1
   DOI (reserved on Zenodo before publishing) or is removed for Gordon's copy (R156 F10, R158 M4a).
2. **Priority wording.** "Our results were obtained independently" cannot be checked from the paper (no dates or
   commits of our first records; Johnson's dataset claims 13,821 of the 13,834 cases we were first for) and has one
   exception inside the paper (N31416 uses Johnson's Theorem 7.11). Soften it, or print dates and commits
   (R156 F11, R158 M3). A decision for the user.
3. **Gordon's 2026 paper.** Cite D. M. Gordon, "Cyclic relative difference sets and circulant weighing matrices",
   J. Algebraic Combin. 63 (2026) 24, arXiv:2501.14924 (its Theorem 12 is the RDS folding of Section 2.3; relevant to
   9.2). By the recipient (R158 m7).
4. **The 231 Johnson-verified cases' key check.** 11.3/11.4 key-check only the 19,162 settled cases; extend
   `keycheck.py` to `cases.tsv` (R156's own check: all 231 match), regenerate (R156 F6, R158 M4d).
5. **"Verify 23 more".** 19 of the 23 are our own answers (settled), 4 are verified (N67, N73, N63319, N44153): split
   the macro (R157 W1).

## Should (small, clear)

- B.3: one program lists the 4,240 candidates, the others agree (R157 O1).
- Credits: complement bounds "in part in [johnson-sds]" (R156 F4 = R158 m13); Theorem 5.3's credit sentence (Arasu's
  result is for difference sets, R156 F3); Delsarte-Goethals-Seidel "remark", "after Bridges and Ryser" (R157 M2, X2);
  C.4's AI statement covers Johnson's dataset too (R157 U1).
- Wording: 10.6 "two independent programs" vs Table 9's one-program columns (R157 U2); translates constant on orbits
  (R157 U3); C.3's He-Wu sentence (R157 U4); "verify" excludes the 87 compiled proofs (R157 U5); the 1,261 (R157 M1);
  "open" vs "not settled here" in 11.3/11.5 (R156 F7); Johnson credit in 7.4 (R156 F2); SOURCES.md line 13 (R157 M4).
- R158's other minor points (m1 to m15, `reviews/R158.md`), e.g. the AGZ table number for CW(195,100) (m6).

## For the user to decide (journal route, not for Gordon's copy)

- R158 M1: for a journal, split the paper (theory; census and formalization).
- R158 M2: Theorem 4.12 (no CW(195,100)) also follows from Arasu 1998 and the nonexistence of CW(65,25); reframe it as
  a highlighted result, and give the count of cases that need the new criteria (deferred: needs a fuller scan).
- R156 F5: Problem 3's closing clause was dropped (it rested on an unreviewed sketch): confirm.
