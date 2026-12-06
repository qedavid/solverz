# Fixes log, fixer A (2026-12-06 night)

Fixer A's files: abstract, Sections 1 to 9, 11, 12, the end matter, Appendix A, `main.tex`. Decisions: the last block
of `review-decisions.md`; findings: R152 to R155. One row per fix: finding, what changed, commit.

| Finding | What changed | Commit |
|---|---|---|
| Decisions 1, 2, 9; R154 F7, F12; R148 O1 | Abstract: settled (our answer) and verified (another source's, checked in Lean) with \sieveElsewhere; first records (\oursFirst cases, \oursSetsFirst sets). Section 1 opening: "settle" and "verify" defined; first records said plainly. 1.1: version 1.2's open cases, He and Wu, our start from \openSnapshot; the 252 split as \correctionsOpen + \johnsonCertified, all verified; "not settled here" defined as neither; one sentence that our results were obtained independently of the sources credited. | see git log |
| R154 F2 | 1.4: "Each criterion that settles a case is proved once in Lean, in general form"; daggered criteria settle none; Baumert's method formalized for cyclic groups only. | see git log |
| R155 O1 | 1.4: new paragraph on earlier formal certificates (Masselot's DRAT proofs, 4ndrxxs and Johnson in Lean, the ProofXiv notes) and what this paper adds. The Lam reference (Bright et al.) not added: not read by the author, no bib entry. | see git log |
| R155 U5 | 1.2: for lambda = 0 the transfer is how the weighing-matrix theory was built (arasu-seberry, agz, tan). | see git log |
| R155 M2 | 1.3: "We single out five." | see git log |
| R154 F5 | 1.5: "the Lean name of every formalized statement". | see git log |
| Decision 3; R154 F1, F13; R155 M3 | End matter's Availability and 11.6: everything behind the paper in the repository at \baselineTag; the Lean library and the sets at Zenodo, \zenodoDOI; "will be deposited" and the commit hash of the unpushed tag dropped; instances.csv = cases we settle, cases.tsv = every case with a Lean theorem incl. the \sieveElsewhere verified. The end matter moved after Appendix D, before the references (`main.tex`); \zenodoDOI's placeholder moved to `main.tex` (now used in 11.6 before the end matter), text unchanged. | see git log |
| R155 U2 | The paragraph "What is formalized and what is computed" (label sec:conventions) moved from 11.1 to Section 2's opening, with the Result clause (formalized as printed or as the Corollary after it; a dagger on a Result means not formalized) and "(not formalized)" in running text; 11.1 points to it; labels E and N point to Appendix B (R153 F11.1: the B.3 side is B's). | see git log |
| Decision 1 (Section 11) | 11.1: the library decides a case; settled here (our answer) or verified here (another source's). "A statement counts as formalized" (not "verified"). 11.5: others' compiled proofs count as neither settled nor verified. 11.6: checks every case settled or verified here. | see git log |
| R155 L6 | 11.3: the two generator faults in two sentences (the twin prime power and (456,116,16) details dropped). 11.5: the sentence on generated files not in the repository dropped (\openLeanOutsideUntracked now unused). | see git log |
| R152 F11 | Problem 1: Johnson's dataset claims, without public evidence, no set on the first and the last group. | see git log |
| R152 F12 | Problem 2: "will appear separately" dropped; the computations said to be recorded in our repository, not formalized; second family 3 <= t <= 84. | see git log |
| R152 F10 | Problem 3: Ma and Schmidt's Lemma 3.2 described as it is (sum over a family R of subgroups of order p^e plus KY); our question named a coarser form. The closing "open for groups with two cyclic factors of order p^2" dropped (it rests on an unreviewed sketch; R152's "a sketch, not reviewed, covers..." not used, as public texts state only what was checked). | see git log |
| R152 F16 (last point) | Problems 4 and 5: "decided in no source we know", as in Table 5. | see git log |
