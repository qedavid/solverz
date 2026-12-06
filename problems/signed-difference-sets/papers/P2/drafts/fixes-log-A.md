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
