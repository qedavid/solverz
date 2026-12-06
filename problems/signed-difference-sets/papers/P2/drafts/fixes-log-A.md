# Fixes log, fixer A (2026-12-06 night)

Fixer A's files: abstract, Sections 1 to 9, 11, 12, the end matter, Appendix A, `main.tex`. Decisions: the last block
of `review-decisions.md`; findings: R152 to R155. One row per fix: finding, what changed, commit.

| Finding | What changed | Commit |
|---|---|---|
| Decisions 1, 2, 9; R154 F7, F12; R148 O1 | Abstract: settled (our answer) and verified (another source's, checked in Lean) with \sieveElsewhere; first records (\oursFirst cases, \oursSetsFirst sets). Section 1 opening: "settle" and "verify" defined; first records said plainly. 1.1: version 1.2's open cases, He and Wu, our start from \openSnapshot; the 252 split as \correctionsOpen + \johnsonCertified, all verified; "not settled here" defined as neither; one sentence that our results were obtained independently of the sources credited. | 3fc7e012 |
| R154 F2 | 1.4: "Each criterion that settles a case is proved once in Lean, in general form"; daggered criteria settle none; Baumert's method formalized for cyclic groups only. | f5510f63 |
| R155 O1 | 1.4: new paragraph on earlier formal certificates (Masselot's DRAT proofs, 4ndrxxs and Johnson in Lean, the ProofXiv notes) and what this paper adds. The Lam reference (Bright et al.) not added: not read by the author, no bib entry. | f5510f63 |
| R155 U5 | 1.2: for lambda = 0 the transfer is how the weighing-matrix theory was built (arasu-seberry, agz, tan). | f5510f63 |
| R155 M2 | 1.3: "We single out five." | f5510f63 |
| R154 F5 | 1.5: "the Lean name of every formalized statement". | f5510f63 |
| Decision 3; R154 F1, F13; R155 M3 | End matter's Availability and 11.6: everything behind the paper in the repository at \baselineTag; the Lean library and the sets at Zenodo, \zenodoDOI; "will be deposited" and the commit hash of the unpushed tag dropped; instances.csv = cases we settle, cases.tsv = every case with a Lean theorem incl. the \sieveElsewhere verified. The end matter moved after Appendix D, before the references (`main.tex`); \zenodoDOI's placeholder moved to `main.tex` (now used in 11.6 before the end matter), text unchanged. | 3d0970f6 |
| R155 U2 | The paragraph "What is formalized and what is computed" (label sec:conventions) moved from 11.1 to Section 2's opening, with the Result clause (formalized as printed or as the Corollary after it; a dagger on a Result means not formalized) and "(not formalized)" in running text; 11.1 points to it; labels E and N point to Appendix B (R153 F11.1: the B.3 side is B's). | be214a19 |
| Decision 1 (Section 11) | 11.1: the library decides a case; settled here (our answer) or verified here (another source's). "A statement counts as formalized" (not "verified"). 11.5: others' compiled proofs count as neither settled nor verified. 11.6: checks every case settled or verified here. | be214a19 |
| R155 L6 | 11.3: the two generator faults in two sentences (the twin prime power and (456,116,16) details dropped). 11.5: the sentence on generated files not in the repository dropped (\openLeanOutsideUntracked now unused). | be214a19 |
| R152 F11 | Problem 1: Johnson's dataset claims, without public evidence, no set on the first and the last group. | 6d221c07 |
| R152 F12 | Problem 2: "will appear separately" dropped; the computations said to be recorded in our repository, not formalized; second family 3 <= t <= 84. | 6d221c07 |
| R152 F10 | Problem 3: Ma and Schmidt's Lemma 3.2 described as it is (sum over a family R of subgroups of order p^e plus KY); our question named a coarser form. The closing "open for groups with two cyclic factors of order p^2" dropped (it rests on an unreviewed sketch; R152's "a sketch, not reviewed, covers..." not used, as public texts state only what was checked). | 6d221c07 |
| R152 F16 (last point) | Problems 4 and 5: "decided in no source we know", as in Table 5. | 6d221c07 |
| Decision 9 (R155 U3) | "Found independently" dropped from the credit lines of `counting.tex`, `characters.tex` (2), `primeonce.tex` (2), `multipliers.tex` (after Cor. 7.x on W, and the three in 7.4, see L3), `constructions.tex`, `technical.tex` (3); each now reads "is also in [x]" or "is [x]'s ..., first public in his dataset"; the independence is said once in 1.1. | aa9068e3, b3a85767 (multipliers, primeonce) |
| R155 L3 | Section 7.4: Lemma 7.9 and Theorem (ramified) first, then Johnson's theorem as the general statement with one sentence on its special cases and his remarks; Theorem (second multiplier theorem) and Remark (second prime) after it as special cases; the four credit sentences now one. Every label kept; no statement changed (defectmult and rem:ramified stay numbered: they have Lean names in Appendix D and Table 12 counts cases for defectmult, so they could not become a sentence). | b3a85767 |
| R155 M4 | Theorem 5.3 headed "Wilbrink's theorem for signed difference sets" (credits in the sentence after it); the conventions say a theorem of an unrefereed source that we formalize is a Theorem with its author in the heading (Johnson's). | b3a85767 |
| R155 L5 (M6) | The G - D principle stays in 2.2 (eq. complement) and the Introduction; Section 7's opening and 7.4's opening point to it; the end of 2.4 shortened. The sentence on Gordon and Schmidt's proof in 7.1 kept (it says which step of their proof needs nonnegativity, not the principle). | 820de314 |
| R155 M1 | Prop. 9.10 and Ex. 9.11: eigenvalues theta_1, theta_2 (not r, s); (9.2) and the proofs of Thms 9.6, 9.7: integers b and e (not c); Thm 5.10(b): y_0 in V (not c); 6.1: m_q (not mu_q). | 5d7240fe |
| R139 U4 | Section 9: "Sets from cyclotomy" is a subsection (label sec:cyclotomy). R139 U2 already done (9.2 says n = \|N\| for the subsection). | 5d7240fe |
| R155 U4 | Def. 8.6: "A twisted contraction is also called a channel, the shorter name used below"; no rename. | 72a3ed63 |
| R155 M5 | Section 8 retitled "Several quotients and twisted contractions"; Appendix A's matching subsection too. | 72a3ed63 |
| R154 instance of R148 W1 | Table 1, block New: "(also in [johnson-sds])" on the bounds from G - D, "(in part in [4ndrxxs])" on the slice congruences. | 72a3ed63 |
| R154 F4 | After Thm 9.7: at n = 4 sets of (a), (64,18,2) and (64,46,30), are also in ProofXiv note A, on several groups of order 64 (the counts six and four have no macro; written without them). | 5d7240fe |
| Decision 2 (1.1) | 1.1 names the main other first records: Johnson's dataset (\johnsonFirst cases, \johnsonSetsFirst sets), Gokanakonda (\gokanakondaFirst cases, \gokanakondaSetsFirst sets), ProofXiv note A (\proofxivASetsFirst sets); Table tab:state has the rest. | 6553c882 |
| R155 M2 | Table 1's placement checked in the build: it now prints before the heading of 1.3 (p. 5), no change needed beyond the wording. | (none) |

## Skipped, left, or for others

- Not tonight (by the brief): R155 U1, C.2's move, R155 L1, L2, L4, Proposition 8.5, anything in Lean.
- R155 O1: the Lam reference (Bright, Cheung, Stevens, Kotsireas, Ganesh) not added: no bib entry, not read by the author.
- R152 F10: the closing clause on which groups remain open dropped rather than reworded (it rests on an unreviewed sketch).
- R154 F9 (the tag must hold the current outputs; \axiomScanTag in 11.1): at the final build, the researcher.
- R154 F1.3 and decision 3: the commit hash of the tag is no longer printed (11.6); the tag is pushed at sending.
- \zenodoDOI keeps its placeholder text (it mentions version 1.0); the DOI replaces it at sending.
- For B: overview.py l. 614, sections/tables.tex l. 24 and build/sieve.tex still call Section 8 "Combining several
  quotients" (now "Several quotients and twisted contractions"); census.tex l. 68 cites sec:skewpds for cyclotomic
  classes of order 8, which are now in their own subsection sec:cyclotomy; R154 F3, F8, F10, R153 F9 (B.1, B.3) and
  F11.1 (labels E and N: Section 2 now defines them, sec:conventions) are in B's files.
