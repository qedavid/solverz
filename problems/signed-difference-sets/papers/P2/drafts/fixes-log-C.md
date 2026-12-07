# Fixer C log, fix agenda of 2026-12-07 ("Should" and R158 m1 to m15)

Scope: `drafts/fixes-agenda-2026-12-07.md`, section "Should"; R158 m1 to m15 except m7 (done). Baseline build before
the fixes: exit 0, 125 pages, errors 0, undefined 0. Commits are named by their summary (`git log`).

| Finding | Change | Commit |
|---|---|---|
| R158 m1 | `pdftitle` moved from the Introduction to `\hypersetup` in `main.tex`'s preamble | P2 PDF title in the preamble |
| R156 F4 = R158 m13 | Table 1's row on the bounds for coefficients $-1$: "(in part in [johnson-sds])", as the body credits one special case | P2 Table 1 credits Johnson's dataset in part |
| R158 m2 | Section 1.1 names the first records of all cases settled here: adds ProofXiv A's cases, 4ndrxxs, Masselot and ProofXiv B (macros) | P2 Section 1.1 names every first-record source |
| R158 m3 | Section 1.1: from the 22,459 to the 22,325, version 2.0 decides 134, we settle 124 of them too, 60 first public with us (macros; 124 replaces R158's 105 after R157 W1) | P2 Section 1.1 explains the step to version 2.0 |
| R158 m10 | Section 1.3's summary of Theorem 4.22(b) adds $2^{\min(t,w)}\mid s$, so it is the full statement | P2 Section 1.3 states Sylow divisibility at p = 2 in full |
| R158 m6 | AGZ's table numbers checked in arXiv:1908.08447v3 (`scratch/lit-p2/agz.pdf`): Table 10 lists CW(195,100) open, Table 9 its Z_39 contraction (multiplier 5, undecided candidates). The `agz` entry says the table numbers are v3's (the journal version is not on disk); after Theorem 4.12 one sentence on their Z_39 attempt and that ours works on Z_65 | P2 AGZ's table numbers and their Z_39 attempt |
| R157 U5 | 10.1's definitions say "a theorem of our library" instead of "a formalized theorem", so the 87 formal proofs of other sources compiled here are neither settled nor verified, as 11.4 says | P2 10.1 defines settle and verify by our library |
| R157 M2, X2, M3 | 10.4: "a remark of Delsarte, Goethals and Seidel [dgs71, §2, remark (ii)]" instead of "the theorem"; Table 6's row adds "after Bridges and Ryser" (DGS's reference [6], checked in `scratch/lit-p2/dgs71.pdf`; no citation, as `refs.bib` has no entry); "We verify these results formally, as we do Johnson's sets" (M3, same sentence: the list now ends with a nonexistence result) | P2 Table 6 credits a remark of DGS after Bridges and Ryser |
| R158 m4 | 10.3's sentence on the 141 parameter sets said directly: "no set with these parameters on another group is in version 2.0 or in the literature (Johnson's dataset not counted)", the definition `existence.py` uses (R152 F3: with Johnson's sets the count is lower, no macro, so not printed) | P2 10.3 says what the 141 parameter sets lack |
| R157 M1 | 10.5: "we settle 	woPrimesSettled{} cases, most of them by criteria that treat one prime at a time": the macro counts every case settled here with two primes in gcd(v,n), not what one-prime criteria settle | P2 10.5 counts the two-prime cases settled here |
| R157 U2 | 10.6: "a program checked its hypotheses for each entry; a second program ... checked them again where it applies", as Table 9 has one-program columns (R157's words) | P2 10.6 says which program checked each entry |
| R157 U2 (Section 2) | Section 2's conventions said the same "two independent programs"; now as 10.6 | P2 Section 2 matches 10.6 on the two programs |
| R158 m11 | Section 2, after "by construction, not a theorem": one sentence that this bears only on whether the printed criterion is the one applied, not on soundness (the Lean theorem states the case's nonexistence directly) | P2 Section 2: by-construction checks do not touch soundness |
| R157 U3 | 10.6 and B.3: the contraction of a translate of $D$, not of $D$, is constant on the orbits of 2 (R157's words) | P2 the (4606,3070,2046) argument contracts a translate |
| R157 O1 | B.3: "one program lists them and finds none with the required autocorrelation, and the other programs agree" (R114 lines 112 to 132: only `z329.py` lists the 4,240); `\landerPrograms` no longer printed | P2 B.3: one program lists the 4,240 candidates |
| R157 U1 | C.4: "The ProofXiv notes, Johnson's dataset and his preprints were generated with AI tools, as their deposits state" (the v1.2 bundle's `AI-USE.md`, checked on disk); `SOURCES.md`'s Johnson v1.2 row names `AI-USE.md` | P2 C.4: Johnson's dataset is AI-generated too |
| R157 U4 | C.3: "our \exHeWuOther{} sets with these parameters come from the methods of Table 4, not from that theorem"; "on the other groups of order 64" (no referent) and the parenthesis citing [ma94, Thm. 5.6(b)] (no longer saying for what; Ma 1994 not on disk) dropped, as R157 proposes | P2 C.3's He and Wu sentence without dangling references |
| R157 M4 | `data/census/SOURCES.md`, Johnson v1.0 row: `first_version` of `johnson-v1.2.tsv` (the census reads v1.2) | P2 SOURCES.md: v1.0's first versions are in johnson-v1.2.tsv |
| R156 F7.1 | 11.3 and 11.5: "not settled here" for "stay open" and "count as open" (some of these cases carry Johnson claims, so they are not among the 924 open) | P2 11.3 and 11.5 say not settled here |
| R156 F3 | After Theorem 5.3: "For difference sets the theorem is Arasu's"; "for n = 2 mod 4" restricted nothing and read as crediting the signed theorem to Arasu | P2 Theorem 5.3's credit is for difference sets |
| R156 F2 | 7.4's credit sentence: Theorem 7.12, Remark 7.13 and the last statement of Theorem 7.10 are special cases of his Theorem 7.11, "which was first public in his dataset" ("all of them" read as our statements; R156's words, without adding Lemma 7.3, whose first record was not checked) | P2 7.4's credit names the special cases of Johnson's theorem |
| R158 m5 | Figure 5's caption: field descent (Section 6) and multipliers (Section 7) form one family | P2 Figure 5 says Sections 6 and 7 form one family |
| R158 m8, R156 F7.8 | Problem 2: the $\lambda = 2$ members of the first alternative (a congruence, not a family in $t$) are named, $(1+k(k-1)/2, 4^t+2, 2)$; our computations point to reviews R135 (second form, $3\le t\le84$) and R136 ($\lambda = 2$, $t\le149$) | P2 Problem 2 names the lambda = 2 members and our records |
| R158 m14 | 10.6's computed claims name their records: the cross-table counts experiments E20 and E21, the (4606,3070,2046) argument `census.py` (bounded check, rerun at every build) and E23 (the unbounded check), the divisible design graph search E36 | P2 10.6 names the experiments behind its computed claims |
| R158 m12 | Four dense sentences split, content unchanged: 10.1 (version 2.0 and the 134 cases), 10.4 (label E and Johnson's answers), 11.5 (the compiled formal proofs of others), 4.3 (the plain counts on the contraction) | P2 four dense sentences split |
| R158 m15 | Bibliography: every unrefereed source already names its kind ("Preprint, arXiv", "Zenodo preprint", "Zenodo dataset", "GitHub repository", "In preparation") except the two ProofXiv entries, now "Note on ProofXiv" (they already say they were generated with AI tools) | P2 the ProofXiv entries say they are notes |

## Skipped, left, or for others

- R158 m9 (the number of parameter sets of the 19,012 settled cases): no macro for it; a count is never typed, so it
  waits for a generator change (with M2(iii)).
- R158 m7: done before (803d46db). R158 M1 to M5, R156 F5, the Theorem 4.12 reframing: not in scope (the user's).
- R156 F7 items 2 to 7 (other wording points) are not on the agenda's "Should" list and were left; F7.8 went in with
  m8.
- R158 m6: the journal version of Arasu, Gordon and Zhang is not on disk; the table numbers are given as those of
  arXiv:1908.08447v3.
- R157 U4: Ma 1994 Thm. 5.6(b) not on disk, so the parenthesis was dropped rather than restated.

Last build (`python -I scratch/paper-build.py fixerC`): latexmk exit 0, 126 pages, errors 0, undefined 0; 5 overfull
boxes, the same as before the fixes (the widest, 7.6 pt, in Figure 5).
