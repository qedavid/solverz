# Audit 2 fixes: R146 to R149 applied to P2

2026-12-05, night, by an agent (the researcher checks). The author decided (2026-12-04) that clear audit fixes are applied by an agent and
checked by the researcher, and that anything needing his judgement is left and listed. Scope: R149 (Appendix A, first
half), R146 (Appendix A, second half), R148 (Introduction, abstract, end matter, Figure 1) and, added during the night,
R147 (Section 11 and the Lean index). Pages are those of `build/main.pdf` (124 pages, built 2026-12-05 03:01; the last build
before this pass, of 2026-12-05 02:15, had 123 pages and is kept as `scratch/audit2/main-before-audit2.pdf`). The
changed pages are in `build/P2-audit2-changed-pages.pdf` (42 pages: 1, 3-6, 36, 56, 58, 62, 71-74, 76-96, 103, 112-118), found by SyncTeX from every
source line changed since c9077f31, plus the pages of the criteria table (names from `overview.py`).

Build: latexmk, no error, no undefined reference, no overfull box (one of 5pt after the R146 fixes was removed in
72b360f6).

## Commits

| Commit | What |
|---|---|
| 0e9fb212 | Appendix A first half (`technical.tex` to A.23), R149; `fielddescent.tex` refers to Result A.20 |
| be7b0b36 | Appendix A second half, R146; `lines.tex` (M10); the criteria table's names in `overview.py` (U6) |
| 7d2d913e | Lean index (`appendix.py`, `sections/appendix.tex`): R147 O1, O2, O4, U2, U4(d), M1, the import-closure check (W1); R149 O1, O2, O3; R146 O3, M9 |
| 18f6e960 | Section 11 (`method.tex`), R147; `constructions.tex` (U4(c)); `opencases.py` splits the outside-root count (O3) |
| b9d5dc64 | Introduction, abstract, Figure 1, R148; macros `\othersFirst`, `\exFirstOthers` (`census.py`, `existence.py`) |
| 72b360f6 | a display of Proposition A.24 that overran by 5pt |

Not mine, in between: 42852b8c and e26ae6e3 (the other session's `General/LineRules.lean`, `General/BlockRules.lean`,
not yet in the root). Once the root imports them, the index rows of Theorem 8.4, Propositions A.11, A.12, A.30, A.31
and A.33 can name the `General.*` forms first, and the CycloFacts clause can go from those rows.

## R149 (Appendix A, first half): 22 findings; 14 applied, 2 in part, 5 left, 1 no change

| Finding | Status | Commit | Page |
|---|---|---|---|
| W1 | applied: the Turyn sentence after Proposition A.14 deleted | 0e9fb212 | 81 |
| O1 | applied as index notes: CycloFacts clause on A.8, A.11, A.12, A.15, A.16 ("which `General.cycloFacts_pow` proves"); "the arithmetic of t as hypotheses, checked for each case" on A.21 to A.23 | 7d2d913e | 112-118 |
| O2 | applied: Remark A.20 is `resultd` "Leung and Schmidt [Thms. A, B]" with a "not formalized" row; its consequence for Z_{p^2 w} follows it, marked not formalized; Section 6 and A.23's paragraph say "Result" | 0e9fb212, 7d2d913e | 84, 35 |
| O3 | applied: (i) "as a test" on A.9, A.14, A.19, and A.19 names `QuotSplit.no_vector_of_split`; (ii) A.2 "in the form E = E^(-1), 4(N(g)+e(g)) = beta"; (iii) A.13 "B = 27 delta and the fibre sizes as hypotheses"; (iv) A.18 "the first states it, the other two are its steps"; (v) A.10 without "; ---", `EOnlyCert` after the semicolon | 7d2d913e | 112-118 |
| U1 | left (author): the y_g of A.22 are always equal by Leung-Schmidt Thm A; proposal below | | |
| U2 | in part: (ii) "compare [Arasu-Ma, Lemma 3.2]" for the first statement of A.23 with n a power of p; (iii) the proof says that it uses gcd(p-1,2w) = 2 only as gcd(p-1,w) <= 2 (the statement keeps the stronger form, as Lean). Left: (i) the relation to Theorem B for gcd(n,w) = 1 (a hand derivation, as U1); (iv) the decomposition f = X + PY in the statement (a change of a numbered statement) | 0e9fb212 | 85 |
| U3 | applied: the finite-check sentence says what is checked, including the library's sign case (n = p(A^2+B^2), `IntegerChannel.sign_pos`) | 0e9fb212 | 85 |
| U4 | left: the framing of A.1 by Gordon's 1994 computation needs that paper (not on disk); Baumert not on disk | | |
| U5 | in part: after A.18, "for a contraction this is the case p = 2, K = 0 of Theorem 4.19; the proposition needs only the equation for f". The Proposition and its proof stay: Theorem 4.19 is stated for contractions, and making A.18 its Corollary rests on the review's reading that 4.19's proof covers every f. Johnson's Lemma 4.1: the compare file's credit is "none" | 0e9fb212 | 83 |
| U6 | applied: "The main text uses only Theorem A.2, in Section 3.3" | 0e9fb212 | 76 |
| U7 | applied: (iii) F for the subgroup Z_2^4 in A.5; (ii) n = p^{2r} in the block setting, with m_i for the cyclic orders (r_i would clash); (i) |U| = 2^e in the setting of A.15. Kept: u = pi_i(h) in A.15, A.16, which is the generator u of P of the setting (M) | 0e9fb212 | 77, 81 to 82 |
| U8 | applied: "integers after scaling", "(since |x| <= m-bar(x), one of its two inequalities alone is then infeasible)" | 0e9fb212 | 78 |
| U9 | left (author): Remark A.9 needs n != 0 (Lean has k != lambda): a change of a numbered statement; proposal below. Applied: A.14 in hypothesis-conclusion form with a proof environment. Johnson's Lemma 3.2: compare file's credit "none" | 0e9fb212 | 81 |
| U10 | applied: "(then t is prime to u)" in A.21; the step rho^p = 1 written out in A.22's proof | 0e9fb212 | 84, 85 |
| M1 | applied: full stop after (A.3); "Three of the following four propositions" | 0e9fb212 | 81 |
| M2 | applied: one sentence pointing to Result 3.7 and Section 3.3 | 0e9fb212 | 77 |
| M3 | left: 306.4 and 304 stay typed, the one exception (they come from a Lean module header, no data file) | | |
| M4 | applied: what the search normalizes and that T has either sign | 0e9fb212 | 79 |
| M5 | applied: the three cases named (343,324,128) in Z_7^3 and Z_7 x Z_49, (343,324,176) in Z_7^3 | 0e9fb212 | 76 |
| M6 | applied: "since a signed difference set has |s| <= k" in A.15's proof; "We do not know whether ..." dropped | 0e9fb212 | 82 |
| M7 | left: Ma and Schmidt's place not found (the reviewer read the first pages; not checked here) | | |
| M8 | no change (the review: the neutral clause is what the decisions ask) | | |

## R146 (Appendix A, second half): 27 findings; 24 applied (8 of them in part), 3 left

| Finding | Status | Commit | Page |
|---|---|---|---|
| O1 | applied: Gordon-Schmidt and Miller's Thm 7 for difference sets, Tan's Thm 3.4 attached to Corollary 8.8, Johnson's [P3, Lemma 8.1, Thm 8.2(a)] "found independently and first public in his dataset [coprime_part_multipliers]". Not done: "say why the remark is restricted" (the reason is what Lean has) | be7b0b36 | 92 |
| O2 | applied with the review's wording: lead-in "stated for cyclic groups; their proofs give ...", credit Arasu-Ma Prop 2.2, Thm 3.1, Lemma 3.2, Prop 2.3, Tan Thm 4.3 | be7b0b36 | 92 |
| O3 | index notes: A.27 "with the class data and the certificate `PeriodPair.PairKills` as hypotheses; the class data `PeriodPairRows.hM7`, `hM7'`, `hM11`, `hM11'`"; A.32 "with t in M(n,r) as a hypothesis"; A.43 "with the integer M ... as a hypothesis". Left: the three Lean corollaries (new Lean) | 7d2d913e | 112-118 |
| U1 | left (author): A.24, A.25 in necessary-condition form (the printed form is the Lean form; a change of numbered statements) | | |
| U2 | left (author): A.26 without the unused block condition (changes the statement) | | |
| U3 | applied (a) "the proof holds for every prime r = 3 (mod 4); the two values are those we use", (b) name "quadratic Gaussian periods", (d) "As N_0 = 0 is admissible, the second alternative needs p > 4|E|". Left: (c) the classical 4n = z^2 + r y^2 (Baumert not on disk) | be7b0b36 | 88 |
| U4 | applied (b): Johnson's Theorem 5.1 with its hypotheses, first in nine_point_plane, "For e = 1 the conditions of Theorem A.29 imply it", then "found independently". Left: (a) u_j defined in the statement (a stronger statement) | be7b0b36 | 89 |
| U5 | applied: "either both signs are feasible, or exactly one sign is and ..."; "The proof gives one position i_y = i_L for all y; the definition allows it to vary" | be7b0b36 | 91 |
| U6 | applied: A.25 restriction to the fixed subgroup, A.28 differences along an involution, A.30 one non-constant coset per line, A.32 fixed translate or constant residues, A.33 channel differences on Z_p x Z_r, A.41 kernel of order 2, lambda of either sign, A.43 even differences on Z_2 x V; also in the criteria table (`overview.py`) | be7b0b36 | 87 to 96, 103 |
| U7 | applied: (L), (C), (J) displayed as items like (M). Not added: "(C) ..., if one exists" (the setting gives t) | be7b0b36 | 89, 91, 94 |
| U8 | applied: "as then n <= k (we cut with n, so that the lists depend only on V, n and t)". Left: A.38 for |E| in {4, 8} and A.39(a) dropped (restructures numbered statements) | be7b0b36 | 94 |
| U9 | applied: (a) "delta not in 2H, or delta not in 4H while n/p is not a sum of two squares" (equivalent, checked by hand), (b) "(p need not divide n)", (c) "suppose that an integer t ... lies in" | be7b0b36 | 92 |
| U10 | applied: t and t' swapped in A.24 (and its paragraph), nu in A.26, N_0 in A.27, beta and t_4 in A.39(b) | be7b0b36 | 86, 94 |
| U11 | applied: the three parameter sets of Z_140, "the first would be a CW(140,121)" | be7b0b36 | 89 |
| M1 | applied: "for a fixed x", t prime to v. Kept: "cyclic" (dropping it generalizes the statement; Lean has a cyclic kernel) | be7b0b36 | 86 |
| M2 | applied: the coordinate quotient defined after A.24 | be7b0b36 | 87 |
| M3 | applied: "twice the number of x that are free at p_0" | be7b0b36 | 89 |
| M4 | applied: [Thm. 8.2] | be7b0b36 | 91 |
| M5 | applied: Tan's Lemma 2.5 with the first relations; "for Hadamard difference sets the coset sums on a quotient of order 4 are Turyn's [Lemma 8]" | be7b0b36 | 93 |
| M6 | applied: "write n = m^2" | be7b0b36 | 93 |
| M7 | left (author): moving A.42's hypothesis out changes the statement (Lean has `hb`) | | |
| M8 | applied: p does not divide 2m "(|V| is prime to the even number n)". Kept: |Q| > 1 (Lean has `hQ1`) | be7b0b36 | 96 |
| M9 | applied: A.29 names `LineBudgets.not_hasSDS` first; A.27 names the class data (O3) | 7d2d913e | 112-118 |
| M10 | applied (`lines.tex`): "the signs of the contractions to Z_p^2/L" | be7b0b36 | 56 |
| M11 | applied: one sentence at the head of A.5; the nine tags of A.5 and A.6 gone | be7b0b36 | 86 to 96 |
| M12 | applied: "Let t be a multiplier with D^(t) = D (Corollary 2.11)" | be7b0b36 | 86 |
| M13 | applied: "in Z_3 x Z_30" closes the sentence | be7b0b36 | 94 |

## R148 (Introduction, abstract, end matter): 26 findings; 15 applied (W1 in part), 5 left, 6 no change; open points 2 and 7 applied, 1, 4, 6 left, 3 and 5 no change

| Finding | Status | Commit | Page |
|---|---|---|---|
| W1 | in part: the item "Large primes" (Corollary 5.7) removed, "Four results show their kind"; the congruences removed from the abstract. Left: the replacement (proposals below) and Table 1's row "Slice congruences ..." (see the 4ndrxxs finding below) | b9d5dc64 | 1, 4 |
| W2 | applied: "(by published results, first in version 2.0 of Gordon's table, or by sets of Johnson's dataset [54])" | b9d5dc64 | 4 |
| W3 | applied with the review's list (version 2.0, Masselot, Johnson's dataset and preprints, Gokanakonda, ProofXiv, 4ndrxxs; He and Wu not named again), "Table 14 in Appendix C counts ... the data file gives the source for each case"; the Johnson citations sorted (M3) | b9d5dc64 | 3 |
| O1 | applied: "For 5,340 of these cases, 430 of them with a set, an earlier public record of the answer is in one of the sources named at the end of Section 1.1." Macros `\othersFirst` (census.py: our cases minus those first public here) and `\exFirstOthers` (existence.py) | b9d5dc64 | 3 |
| O2 | left (author): the ten Feng-Momihara-Xiang sets in our count | | |
| O3 | left (author): the use-of-AI wording; proposal below | | |
| O4 | applied: "every numbered Theorem, Proposition, Lemma and Corollary is formalized" | b9d5dc64 | 6 |
| O5 | applied: moved to "Carries over" as "The zero-count bound for weighing matrices of odd order, for v odd and lambda even" | b9d5dc64 | 5 |
| U1 | left with open point 1 (Theorem 1.1 as a count) | | |
| U2 | left (author, tomorrow): which version is the reference | | |
| U3 | applied: under "New" as "Bounds on the number of coefficients -1, from G - D >= 0" | b9d5dc64 | 5 |
| U4 | applied: "in the order of Table 1" deleted | b9d5dc64 | 6 |
| U5 | applied: "by a theorem about the case, or about every case of a list that contains it (Section 11.2)" | b9d5dc64 | 6 |
| U6 | applied: "For cyclic G these are the ternary sequences with two-level autocorrelation [hrs]; constructions are in [gordon, hcg]." | b9d5dc64 | 3 |
| U7 | applied: "Such R exist in cyclic groups whenever m + 1 is a prime power (Bose; Section 9.2)." | b9d5dc64 | 4 |
| U8 | no change (the review: none needed) | | |
| U9 | applied as open point 7, option 2: Section 1.4 is "Formal verification", the related work closes Section 1.1 (five subsections stay) | b9d5dc64 | 6 |
| U10 | no change (the review: keep "as the preprint states"; see O3) | | |
| M1 | applied with W1: "the order n" left the abstract with the congruences | b9d5dc64 | 1 |
| M2 | applied: "group order v" in the axis label, the caption and the text | b9d5dc64 | 4 |
| M3 | applied: the Johnson citations in number order | b9d5dc64 | 3 |
| M4, M5, M6 | no change (the review: wording only / tolerable / correct) | | |
| M7 | no change here: Table 14's column sums to 19,098 (the FMX ten and the 13 first in this paper have no row); for the tables part of the audit and O2 | | |
| M8 | left (author): ask Gordon before quoting his email | | |

## R147 (Section 11 and the Lean index): 19 findings; 16 applied, 1 checked without change, 2 left

| Finding | Status | Commit | Page |
|---|---|---|---|
| W1 | left (author): a new baseline tag and the reruns. Applied the part on `appendix.py`: names are checked against the git-tracked modules of the root's import closure (3,234 modules at HEAD), read from the working tree, not from the tag (the tag is what W1 replaces) | 7d2d913e | |
| W2 | applied: Results res:ajmp and rem:leungschmidtAB in the dagger list. Not done: a generator for the list (optional) | 18f6e960 | 73 |
| W3 | applied: Proposition A.39(a) | 18f6e960 | 73 |
| O1 | applied: one sentence in 11.1 (finite checks formalized as the soundness of the check, marked in the index); "(as a test)" on 15 rows; `QuotSplit.no_vector_of_split` in A.19's row. Not marked: A.43, whose `SpikeRule.even_of_spike` is a general theorem (with M as a hypothesis, R146 O3) | 18f6e960, 7d2d913e | 71, 112-118 |
| O2 | applied: the CycloFacts clause on Theorems 8.4, A.8, A.15, Corollary A.16, Propositions A.11, A.12, A.30, A.31, A.33, A.40 | 7d2d913e | 112-118 |
| O3 | applied: "For 12 cases ... the repository has a Lean file that the root does not import (not built, or not compiling), and for 11 more there is only a generated file, not in the repository, from the generator whose fault is described above; all of them count as open" (`opencases.py`: `\openLeanOutside` counts tracked files, `\openLeanOutsideUntracked` the rest) | 18f6e960 | 73 |
| O4 | applied: the index preamble says "or a theorem about a list of rows that contains the case" | 7d2d913e | 112 |
| O5 | applied: "cannot become a false theorem ...; a theorem about the wrong case is caught by the check of Section 11.4" | 18f6e960 | 73 |
| U1 | applied: the kernel's numeral arithmetic and the Mathlib definitions; Grp unfolds "in the file papers/P2/data/method/example.lean" | 18f6e960 | 71, 72 |
| U2 | applied: `TESTS` in `appendix.py` (res:onezero, cor:mod8, thm:epattern, thm:edge, cor:edgeblocks, prop:forced, prop:klein, prop:halvedjoin, thm:doubling); empty claim groups dropped (no "; ---"); N31416's theorem in the row of Theorem 7.13 | 7d2d913e | 112-118 |
| U3 | applied: "or the bound of the lemma fails (the test also checks two elementary conditions: ...)" | 18f6e960 | 72 |
| U4 | applied: (a) Introduction (R148 O4); (b) Result with dagger (R149 O2); (c) "(not formalized)" after the ovoid sentence and after [bvls73] (`constructions.tex`); (d) "A Result is formalized as printed, or in the form of the Corollary after it, as its row says" | 18f6e960, 7d2d913e | 58, 62, 112 |
| U5 | applied: heading "What is formalized and what is computed" | 18f6e960 | 71 |
| M1 | applied: "in the namespace General" | 7d2d913e | 112 |
| M2 | left (author): the axiom scan at the final tag | | |
| M3 | applied: "The last logged builds of ..." | 18f6e960 | 73 |
| M4 | applied: "of every formalized statement" | 18f6e960 | 74 |
| M5 | checked, no change: Pott's own text refers to the twin prime power sets as "(Result 2.1.9)" (code chapter, `scratch/lit-p2/pott-1995.pdf`) | | |
| M6 | applied: `k lam` | 18f6e960 | 71 |

## For the author

**R148 W1, the replacement for Corollary 5.7 among the new results** (checked against `johnson-preprints-compare.md`,
4ndrxxs' repository as copied in `scratch/4ndrxxs-build` (README and `designs/*.lean`, read only), and the two
ProofXiv notes as extracted in `scratch/r-proofxiv/extract`):
1. Theorem 4.22 (Sylow divisibility). Johnson: verdict b, ours first (C22, public 2026-11-19), his P3 Cor 3.6 calls
   itself a special case of our work. 4ndrxxs: only the first sentence of (b), n a square for |G| even
   (`SignedQuotient.even_norm_square`); nothing on the divisibility of s. ProofXiv: nothing. Recommended.
2. Theorem 8.2 (line sums at n = p^2). Johnson: a*, sketched without proof in his dataset (`radon_prime_square`,
   2026-11-29), ours first (C44, public 2026-11-19). 4ndrxxs, ProofXiv: nothing (no line or Radon argument).
3. Theorem 8.9 (Arasu and Ma's theorem for lambda != 0). Johnson: a. 4ndrxxs, ProofXiv: nothing (no channel or
   weighing-matrix result). For lambda = 0 it is Arasu and Ma's, as Section 8 says.
4. Theorem 5.6 in full: not recommended without a clause. 4ndrxxs' `SignedCrossRows.lean` (`row_cross_dvd`, used in
   `SignedMixedVariance.lean`) proves for a signed difference set on Z_p x H with p || n and p prime to |H| that p
   divides s*c_ij(t) + lambda*m_i*m_j for the cross-correlation c_ij of two different rows i, j (s = n/p, m_i the row
   masses); this is the congruence between different cosets for signed difference sets, f = 0 (their repository was
   created and pushed 2026-11-28, per `scratch/r-others/report.md`; I assume the file was in it, not checked against
   their git history). What stays new in Theorem 5.6 is the
   form for every integer element a and the form with a^(p^f). Section 5's credit (`primeonce.tex` l. 157 to 158,
   "the case i = j, f = 0 ... is also in [4ndrxxs]") then says too little; proposed: "For signed difference sets the
   case f = 0 of Theorem 5.6 is also in [4ndrxxs]." Table 1's row under "New", "Slice congruences at a prime that
   divides v and divides n exactly once", needs the same care (left as it is).

**Other decisions** (each with the review's proposal):
- R148 O2: the ten Feng-Momihara-Xiang sets in the count of 482 (move them to "decided by published results", or say
  why they stay).
- R148 O3: the Use of AI statement. The review's proposal: "The mathematics, the searches, the Lean formalization and
  the text of this paper were produced with AI assistance (Anthropic's Claude) under the author's direction. Every case
  counted as settled and every numbered statement without a dagger is checked by Lean. Statements with a dagger and
  computed claims are not; separate AI reviews tried to refute each result before it was recorded. The author takes
  responsibility for the content."
- R148 M8: ask Gordon before quoting the email of 19 November 2026.
- R148 open point 1 and U1 (Theorem 1.1 as a count; if kept: version 1.2, no percentage, a shorter lead), U2 (the
  reference version and the one sentence against version 2.0: 22,325 open there, 19,016 of ours among them).
- R148 open point 4 (optional): "(for lambda = 0 already by a circulant weighing matrix of Arasu and Seberry)" after
  the multiplier-theorem sentence of Section 1.2.
- R148 open point 6: Section 11.6 and the Availability statement (DOI placeholder, tag not on a remote): after the
  decision on the push and the deposit.
- R148 "Not checked 3": "most were found by searches that the theory guides" (Section 1.3) next to the 394 sets first
  in Johnson's dataset: keep only if our searches found them without his data.
- R149 U1: by Leung and Schmidt's Theorem A the hypotheses of Proposition A.22 give p^2 not dividing F(u,n), so all y_g
  are equal. The review's sentence after the proposition: "By Theorem A of Leung and Schmidt (Result A.20) the y_g are
  in fact equal, since the hypotheses on t give p^2 does not divide F(u,n); the library verifies their equality for
  each case by a finite check instead (Appendix B)", and the consequence p(p-1)n <= (u/p)(p^2-1) as a statement with
  a dagger. A hand derivation of the reviewer only: it needs a check (and Lean to drop the dagger). The same for
  R149 U2(i) (Theorem B for gcd(n,w) = 1; what A.23 adds is gcd(n,w) > 1).
- R149 U2(iv): Theorem A.23 with the decomposition f = X + PY, X in Z[Z_w] with coefficients in [-2,2] and
  XX^(-1) = n, and n <= 4w "in particular" (a stronger numbered statement; Lean has the bound).
- R149 U9: Remark A.9 without "n != 0" excludes nothing for n = 0 (Lean has k != lambda). Proposed: "In the setting
  (M) with n != 0, ...", and a Proposition instead of a Remark if the author wants it numbered as a criterion.
- R146 U1, U2: A.24 to A.26 in necessary-condition form, with the review's wording (U1, U2); their Lean theorems
  are in the search form, so the index rows would then say "as a test" for a differently shaped statement.
- R146 U4(a): A.29 with Delta_y and u_j defined in the statement.
- R146 U8 (second half): A.38 for |E| in {4, 8} ("the proof is the same for every e"), A.39(a) dropped.
- R146 M7: A.42 with beta = (eps sigma_Y - q)/|U| printed and its hypothesis moved to the channel sentence.
- New Lean (from the reviews): R146 O3 (A.27 for r = 7, 11 with the printed hypotheses; `dichotomy` without `hmul`;
  `even_of_spike` with M from the Chinese remainder theorem); R149 O1 for A.8, A.15, A.16 and A.21 to A.23 (the other
  session has General forms for A.11, A.12 and the line rules, not yet in the root); R147 W1 (new baseline tag, then
  `size.py`, `keycheck.py`, `method.py`, `numbers.py`, `appendix.py` and the axiom scan, M2).
- Sources not on disk: R149 U4 (Gordon 1994; Baumert), R146 U3(c) (Baumert, the classical 4n = z^2 + r y^2).
  R149 M7 (Ma and Schmidt's place): the paper is on disk (`scratch/lit-p2/ma-schmidt.pdf`), not read in this pass.
- R149 M3: 306.4 and 304 stay typed (from `MarkedCountsInt.lean`'s header; no data file for a macro).
