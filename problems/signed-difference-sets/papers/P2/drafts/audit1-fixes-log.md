# Audit 1 fixes: R138 to R143 (and R144) applied to P2

2026-12-04, 21:20 to 22:05 WEST. The user approved (2026-12-04): apply every finding whose fix is clear, leave the
listed exceptions. Pages are those of `build/main.pdf` (117 pages, built 21:57; baseline `build/P2-baseline6.pdf` has
114). The changed pages are in `build/P2-audit1-changed-pages.pdf` (59 pages: 4-17, 19-31, 33-35, 37-52, 54-59,
107-113), found by SyncTeX from every source line changed since the tag `p2-baseline-6`, plus the bibliography page
113 (Arasu and Xiang is newly cited; amsplain renumbers the later references, so citation numbers change on other
pages too).

Build: latexmk, no error, no overfull box, one undefined reference (`fig:open`, as at the baseline).

## Commits

| Commit | What |
|---|---|
| 89fee058 | Section 4, R141 |
| 33c53867 | Section 2, R140 |
| 24bb3cb3 | Section 3, R140 |
| 618ec493 | Section 7, R138 (and the Table 2 caption in `existence.py`) |
| 88936513 | Section 8, R142 |
| 7bc819da | Section 9, R139 |
| b39faa2c | Section 3, R140 U1 as the user decided (R144): Proposition 3.6(b), Result 3.7 with a dagger |
| d2517b46 | Lean index: `appendix.py` gets CLAUSE (a checked remark after a row's names); rows for R138-R142 |
| 2f41430e | Section 5, R143 |
| 0842a5c4 | Section 6, R143 |
| 8c8a1c3c | Lean index: every printed name resolves (R143 W1), 41 names fixed |
| 22416b8e | Section 8, three renames 88936513 missed |
| 8d8e0f2a | Example 3.5 names its group (`overview.py` reads it) |

## R140 (Sections 2, 3)

| Finding | Status | Commit | Page |
|---|---|---|---|
| W1 | applied: Proposition 3.6 has its proof (mod-4 count, then real character values), DGS for lambda != 0, the PDS step is Theorem A.2, heading "one zero" | 24bb3cb3 | 10 |
| W2 | applied: Result 2.3 credited to He-Wu's proof; Gordon's s >= 0 convention in the text | 33c53867 | 5 |
| W3 | applied: Result 2.10 with n != 0; first clause of Corollary 2.11's proof dropped | 33c53867 | 7-8 |
| O1 | applied: "and n = 1 (mod 4)", in the text and in the index row of Result 2.8 | 33c53867, d2517b46 | 7, 107 |
| O2 | applied: "a signed difference set that is not a difference set" | 33c53867 | 7 |
| O3 | applied: He-Wu Lemma 4.1; see also Gordon Lemma 5.2 | 33c53867 | 6 |
| U1 | applied as the user decided (R144 F1, F2, F6): v >= 2, part (b) (n = 3 mod 4: v odd, lambda = -1, skew), Result 3.7 with a dagger (AJMP Lemma 2.1, Thm. 1.1), HRS Thm. 4 and HCG Section 3 for the other direction, the consequence for n = 1 (mod 4) marked not formalized. `FullWeight.e_neg`, `e_add_N` assume 4 \| lambda - v + 2, so they do not give (b): (b) is marked "(not formalized)" in the statement, and the index row says "part (a); part (b) is not formalized". N29069 and "m divides v": left for the user | b39faa2c | 10-11 |
| U2 | applied: Example 3.5 is (54,52,16) in Z_3 x Z_18, "nor in any other group of order 54"; index row names ComplementRows.N469, N470 | 24bb3cb3, 8d8e0f2a, d2517b46 | 10, 107 |
| U3 | applied: "(the intersection numbers of [Lander], [AGZ])"; the fold distinguished from the folding of [Arasu-Hollon], [AGZ] | 33c53867 | 5, 7 |
| U4 | applied (a) Arasu-Hollon Thm. 2.1, AGZ Lemma 2.5; (b) Ma's survey; (c) Arasu-Dillon; (d) Turyn; (e) Pott 1.1; (g) Lander, Tan Def. 3.1. Left: (f) the credit of the fold (Arasu-Dillon not on disk, the review is unsure) | 33c53867 | 4-7 |
| U5 | applied: "An integer t prime to e" | 33c53867 | 5 |
| U6 | applied: "The criteria of Sections 3.1 and 3.2" | 24bb3cb3 | 8 |
| U7 | applied: Wallis-Whiteman Section 2, Arasu-Seberry Thm. 1(iv); what Corollary 3.2 gives; Christian-Shader as "see also" | 24bb3cb3 | 9 |
| U8 | applied | 24bb3cb3 | 10 |
| U9 | applied: the matrix is M | 33c53867 | 6 |
| M1, M2, M9, M10 | applied | 33c53867 | 4, 8 |
| M3 | left: Tan quotes McFarland's thesis as "Thm. 9.1", Gordon-Schmidt as "Thm. 6"; the thesis is not on disk | | |
| M4 | left: Gordon's journal version not on disk | | |
| M5, M6, M8 | no change (the review says fine / nothing to change) | | |
| M7 | applied for Lemma 2.6 (element and addEquiv forms); left: rows for Definitions (the index has no mechanism for them) and the squarefree name in the row of Corollary 2.11 | d2517b46 | 107 |

## R141 (Section 4)

| Finding | Status | Commit | Page |
|---|---|---|---|
| W1 | applied: "the layered form of Ma's lemma of Arasu, Davis, Jedwab and Ma (see [ma-schmidt-jcta, Lemma 2.3])" | 89fee058 | 17 |
| O1 | index note applied (rows of 4.11, 4.15, 4.19: "the hypothesis CycloFacts by General.cycloFacts_pow"); the `General.*` wrappers are for the user (new Lean) | d2517b46 | 107-108 |
| O2 | index row applied (boxOk_of_congr, then the composite-modulus theorems). "n != 0" kept: dropping it would make the lemma more general than `boxOk_of_congr`, which assumes the coset sums are not all equal; the row says n != 0 gives that | d2517b46 | 107 |
| O3 | index row applied: `SelfConjValue.exists_prim_eq_ram` first, "in the equivalent form on the primitive part" | d2517b46 | 107 |
| O4 | left for the user; wording proposed below | | |
| U1 | applied: elementary proof, Turyn's even-power fact (not formalized) | 89fee058 | 12 |
| U2 | applied: n = p^{2r} in Theorem 4.19, its paragraph, proof; Section 8 quotes it at r = 1 (88936513). Appendix A (`technical.tex` l. 250) keeps its own n = p^{2a}: outside my scope, consistent locally | 89fee058 | 19-20 |
| U3, U4 | applied: Turyn's Thm. 6, Cor. 1, Lemma 5; Arasu-Seberry through [arasu-seberry, Thm. 3]; the trivial set for p = 2, j >= 2; both marked not formalized | 89fee058 | 16 |
| U5 | applied with the review's wording; `\plainCountsCases` now prints 1,763 | 89fee058 | 17 |
| U6 | applied: the remark before Corollary 4.7, part (b) for products of prime powers (not formalized) | 89fee058 | 13-14 |
| U7 | applied: "If a multiplier t ... fixes h_0 ..." (not formalized) | 89fee058 | 15 |
| U8 | applied: the minimum p(p-1) proved (residue l, t_x in {0,-1}) | 89fee058 | 20 |
| U9 | applied: (a), (b) state n = m^2 as a conclusion ((b) with H != 0, equivalent: for H = 0 the old (b) was trivial), proved in one line in the proof; heading and title in one order; Turyn Lemma 3 dropped for (c); index row adds `General.exists_sq_of_two_quot` | 89fee058, d2517b46 | 21-22 |
| U10 | applied: Turyn's Thm. 6 with Lemma 5, why the case was open, Arasu Thm. 4(i) | 89fee058 | 16 |
| U11 | applied: content only for signed sets, "modelled on"; index row names `General.IsSDS.prime_dvd_lam_of_cyclic_sylow` | 89fee058, d2517b46 | 17, 107 |
| U12 | applied: "compare the repeated descent" | 89fee058 | 17 |
| M1 | applied: Q is H in Corollary 4.5; coprime prime powers give m \| chi(a) | 89fee058 | 13 |
| M2 | no change (the review says fine) | | |
| M3 | left: Kronecker 1857 / Washington not on disk | | |
| M4, M5 | index rows applied (4.13(b) squared; `sds981_eq_subgroup_sum`; 4.21 as tests) | d2517b46 | 107-108 |
| M6 | left for the trim: "Proposition" for Theorem 4.8 would change references in Sections 8, 10 and Appendix A | | |
| M7 | applied: w >= 1, the bound is never below 3; the coined-name sentence dropped; Paley sentence not formalized | 89fee058 | 23-24 |
| M8, M9 | applied | 89fee058 | 11, 20 |
| unnumbered statements | the five R141 names are marked "(not formalized)" | 89fee058 | 16, 19, 15, 24 |

## R138 (Section 7)

| Finding | Status | Commit | Page |
|---|---|---|---|
| O1 | applied: "McFarland's multiplier theorem [thesis, Thm. 6] in the form quoted in [GS, Result 1.4], [LMS, Result 1.3]"; the group-ring statement "(McFarland [thesis]; see [Miller, Thm. 6])" | 618ec493 | 35 |
| O2 | applied (user decision 2026-12-04): Arasu and Xiang, as quoted in [arasu-seberry, Thm. 12], at Corollary 7.2 and at the general form; the bib entry is complete | 618ec493 | 34-35 |
| O3 | applied (with M7: [GS, Result 1.3]) | 618ec493 | 41 |
| U1 | left for the user: the strong form of Theorem 7.10 needs new Lean | | |
| U2 | applied: the containment sentence after Theorem 7.13; the structure is for the trim | 618ec493 | 42 |
| U3 | applied: the parity remark marked not formalized; dropping the clause needs the parity in Lean (for the user) | 618ec493 | 34 |
| U4 | applied: the valuation identity (7.1) displayed in Corollary 7.2's proof, cited from 7.10 and 7.11 | 618ec493 | 34, 40-41 |
| U5, U6 | applied | 618ec493 | 41-42 |
| U7 | applied for Proposition 7.16 (n <= 2F; example: 2F = 190). Left for Proposition 7.15: the cancelled form l n <= (l+1)U is false for l = 1 (g = 0) and needs g != 0, beyond the review; Lean has the uncancelled form | 618ec493 | 43 |
| U8 | applied: title "The First and Second Multiplier Theorems fail for signed difference sets" | 618ec493 | 35 |
| U9 | left: McFarland and Ma 1990 not on disk | | |
| U10 | applied | 618ec493 | 43 |
| M1, M2 | index rows applied (translate; the isSDS theorems) | d2517b46 | 109 |
| M3 | left (new Lean) | | |
| M4, M8, M9, M11, M12 | applied | 618ec493 | 35-43 |
| M5 | applied: "The stored sets" in `existence.py` | 618ec493 | 38 |
| M6 | left: |s| in Lemma 7.9 / Theorem 7.11 changes the statements and their Lean form | | |
| M7 | applied with O3 | 618ec493 | 41 |
| M10 | applied as a sentence after Theorem 7.13 (n = 0: D is 0 or +-G) | 618ec493 | 42 |

## R142 (Section 8)

| Finding | Status | Commit | Page |
|---|---|---|---|
| W1 | applied: p not dividing \|V\| in Theorem 8.4; the proof reduces through G = K x V' | 88936513 | 46 |
| W2 | applied: `ma-schmidt-jcta` | 88936513 | 47 |
| O1 | applied with the review's wording, and A = 0 for lambda = 0, p >= 7 (not formalized) | 88936513 | 51 |
| O2, O3 | applied | 88936513 | 49 |
| O4 | index note applied ("for a given primitive root t, the certificate ArasuMa.A1Base"); the Lean corollary is for the user. Theorem 8.4's row names `General.cycloFacts_pow` | d2517b46, 8c8a1c3c | 110 |
| U1 | applied: "extend ... to lambda != 0"; title kept | 88936513 | 44 |
| U2, U3, U5 | applied | 88936513 | 45, 50, 52 |
| U4 | applied (a) p for the prime of Theorem 8.4, (b) "V in the place of K", (d) Proposition 8.5's r, N, mu; (c) not done (the review asks "at least" a, b, d) | 88936513, 22416b8e | 46-48 |
| U6 | applied (the nine values of lambda, the lambda = 0 case, pointer to Section 10.5); the place in Schmidt's Lecture Notes is left (not on disk) | 88936513 | 49 |
| U7 | left: Liebler 1993 unverified; "for any D in Z[G]" would make Lemma 8.1 more general than its Lean form | | |
| M1, M2, M5, M7, M8, M9 | applied | 88936513 | 46-52 |
| M3, M10 | no change needed | | |
| M4 | index note applied (the formula for k is a step of `LineBlocks.not_hasSDS`); the Lean corollary is for the user | d2517b46 | 110 |
| M6 | left (optional; the general form changes Corollary 8.8) | | |

## R139 (Section 9)

| Finding | Status | Commit | Page |
|---|---|---|---|
| W1 | applied | 7bc819da | 59 |
| W2 | applied: He-Chen-Ge Section 5; (73,36,4), (73,64,0), (89,33,1) are in Gordon's table (N970, N982, N1549), (73,64,0) is a CW(73,64). Left: the comparison with Gordon 2023 Section 3 and a source for the family CW(q^2+q+1, q^2) (not on disk) | 7bc819da | 58-59 |
| O1 | applied (user decision 2026-12-04): Proposition 9.10 kept, AJMP Thm. 1.1 sentence after it (with B != empty, G - 0, which give Q and -Q^(-1)); the opening is unchanged | 7bc819da | 58 |
| O2 | applied: "Proof (computer-assisted)" and the independent search for p <= 10^5 (E6). Left: the counts (501, 868, 119 from `claims/C114.md`, no data file for a macro) and the archive location | 7bc819da | 59 |
| O3 | applied | 7bc819da | 55 |
| O4 | index notes applied (Examples 9.4, 9.11) | d2517b46 | 111 |
| U1, U2, U5, U6, U9, U10 | applied | 7bc819da | 52-58 |
| U3 | applied: G - Y from a Singer difference set, two-line proof (not formalized), FMX credited | 7bc819da | 58 |
| U4 | applied: one clause in the opening. Left: the subsection 9.5, because `census.tex` l. 98 points to `sec:skewpds` for the cyclotomic classes and would then point to the wrong subsection | 7bc819da | 52 |
| U7, U8 | left: Polhill 2009, Davis-Xiang, Lehmer 1955, Storer not on disk | | |
| M1 | applied for IsRDS (5 names). The Doubling part is wrong: `isSDS_double` and the others are outside the namespace Doubling (`Doubling/General.lean` closes it at l. 59), so they keep their names | d2517b46, 8c8a1c3c | 111 |
| M2 | left: the reason given (w even makes 3 \| p) holds when 3 \| w/2 but I could not confirm it otherwise | | |
| M3, M4, M5 | applied | 7bc819da | 54-57 |
| M6 | no change (taste) | | |

## R143 (Sections 5, 6)

| Finding | Status | Commit | Page |
|---|---|---|---|
| W1 | applied: `appendix.py` reads the namespaces of the sources and fails unless every printed name resolves; names given without their namespace are printed with it. 41 names fixed (the 4 of R143, 37 in other rows) | 8c8a1c3c | 107-112 |
| O1 | applied: the opening names every integer element of Z[Z_pe] as new; after Theorem 6.7 the Corollary 5.7 and 4ndrxxs clause (not formalized); Example 6.8 says Corollary 5.7 excludes it too | 0842a5c4 | 29, 33 |
| O2 | applied as "compare": Tan's Result 8.7(b) (Arasu-Ma for cyclotomic group rings) at Theorem 5.10 | 2f41430e | 28 |
| O3 | applied: the text (not formalized) and the index row "not formalized as stated" | 0842a5c4, 8c8a1c3c | 30, 108 |
| U1, U2, U4, U7 | applied with the review's wording (U7: Result kept, sentence after it) | 2f41430e, 0842a5c4 | 25-26, 31 |
| U3 | applied (no known set; none for n/p <= 30; the three conditions, not formalized); the count clause is omitted (counts stay in the tables) | 2f41430e | 25 |
| U5 | applied: F(u, n) defined after Result 6.1 from Tan Def. 2.10, and computed in Example 6.5. Left: "the smallest F is F(u, n) or F(u, n)/2 for u <= 240, n < 200" rests on a review script, not an experiment | 0842a5c4 | 29, 31 |
| U6 | applied without Leung-Ma-Schmidt 2004 (not on disk) | 0842a5c4 | 33 |
| U8 | left: Schmidt JAMS 1999, the Lecture Notes numbers and the factor 1/4 (from memory) | | |
| M2 | applied: Corollary 5.2 for nontrivial psi; the index gives the Lean form with psi(G) = 0 | 2f41430e, 8c8a1c3c | 24, 108 |
| M3, M4, M6, M7, M10 | applied | 2f41430e, 0842a5c4 | 24-33 |
| M8 | applied: Theorem 6.4 is "the F-bound from multipliers" | 0842a5c4 | 31 |
| M1, M5, M9 | no change (Lean's hypotheses; harmless; n != 0 is Lean's form) | | |

## For the user

New Lean (index notes added where the review offered them):
- R138 U1 (strong form of Theorem 7.10), U3 (the even-power parity, then drop the clause of Corollary 7.2), M3 (one
  corollary for Theorem 7.11's last statement).
- R141 O1 (`General.ma_comb`, `General.ma_mod8`, `General.block`).
- R142 O4 (a corollary that constructs the A1Base data), M4 (the formula for k).
- R140 U1: a lemma for Proposition 3.6(b) from `FullWeight.autocorr_eq` would remove its "(not formalized)".

Sources not on disk: R140 U4(f), M3, M4; R141 M3; R138 U9 (McFarland-Ma 1990); R142 U6 (Schmidt LNM place), U7
(Liebler 1993); R139 W2 (Gordon 2023 Section 3, the CW(q^2+q+1, q^2) family), U7 (Polhill, Davis-Xiang), U8 (Lehmer
1955, Storer); R143 U6 (Leung-Ma-Schmidt 2004), U8 (Schmidt JAMS 1999, LNM numbers).

Decisions:
- R141 O4, proposed wording. Section 4, after Example 4.20: "The lemma of Ma and Schmidt is proved for subsets of the
  group. If the X_U may have any integer coefficients, its conclusion holds on Z_3^2 for every element whose
  nontrivial character values are divisible by 3, since such elements span the same lattice as the cosets of the
  subgroups of order 3; the example shows that Corollary 4.10 fails for every subgroup of order 3." Open problem 3:
  "Let D be a signed difference set in G with a non-cyclic Sylow p-subgroup and p^b dividing every chi(D),
  chi != chi_0. Is D = p^b X + sum_U U X_U, the sum over the subgroups U of order p, with X and the X_U having
  coefficients in {0, +-1}? With integer coefficients the question is a lattice question, trivial on Z_3^2."
- R139 U4: a subsection 9.5 needs `census.tex` l. 98 to point to it.
- R141 M6 (Theorem 4.8 as a Proposition), R138 U2's structure, R139 M6: at the trim.
- R138 U7 for Proposition 7.15 (add g != 0 and cancel?), R138 M6 (s or |s|), R142 M6, R139 M2.
- R139 O2: counts as macros need a data file for C114's computation, and the archive place of the program.
- R143 U5's computed sentence: record the comparison as an experiment first, or leave it out.
- Proposition 3.6(b) is marked "(not formalized)" inside a numbered statement, which Section 11.1's convention does
  not foresee; the alternative is a separate statement with a dagger. Section 11.2's list of daggers
  (`method.tex` l. 122) does not name Result 3.7 yet (outside my scope).
- N29069 and the "m divides v" strengthening (R144 F4): as decided, waiting.
