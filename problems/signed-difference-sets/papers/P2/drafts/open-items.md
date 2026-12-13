# Open items: the later list (cleaned 2026-12-04)

The running work, the compute and paper lists and the decisions of 2026-12-01 are all done, superseded or in the
current plan `drafts/plan.md`; their state of 2026-12-01 is in git history. What stays here is the list of
long-running work after the paper is with Gordon.

## Later, after the paper is with Gordon (the user, 2026-12-03: long-running work, filled in over the coming weeks)

The paper marks each as not formalized until it is done.
- Theorem A's last case N9542: a pruning orbit search in Lean with a soundness proof (`scratch/theoremA/notes.md`, the
  generator `solver/johnsonarows.py`). N33766 and N33768 are settled by the order-8 join (Z116, 2026-12-04).
- Klein3Rows Parts 11, 13, 14, 15 (ten cases; the 2026-12-05 decision 8b: a cheaper certificate after Gordon): the generator wrote a false certificate row (N18641, a case on [2, 2, 66]); fixed 2026-12-05 (de34b09d), N37218, N37219 built (Part12), the other ten need a cheaper certificate (pair filter, klein3-candidates.md); fix
  `solver/klein3rows.py`, regenerate, rebuild (about 2 h per part).
- E38: the 17 TomographyLatRows rows (regenerate with `solver/tomolat.py write`, build, commit).
- C112 (Z7 x Z49, 7 cases, 3 to 6 days); C115 (non-cyclic extension, 5 cases); C113 step 2 (18 cases and N27293/4,
  N341's row); the cyclotomic slice congruences; the Bose family; McFarland's M' theorem.
- MFGRows Parts 10, 09, 03: above 15 GB, they do not fit this PC.
- The cross-table exclusions: Lean certificates; a possible short note.

- Four open cases excluded by line tomography on Z9 x Z3, by computation only (E40, 2026-12-04; a second program agrees): N8521 (189,148,81) in Z3 x Z63, N23592 (297,28,1) and N33274 (351,29,2), N33715 (351,326,299) in Z3 x Z99 / Z3 x Z117. Three may fall to integrality mod 3; a direct search for N8521 did not finish at 2e9 nodes. Lean rows, a refuter, then Solutions.
