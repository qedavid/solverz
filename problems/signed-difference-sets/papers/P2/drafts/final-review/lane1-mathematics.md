# Lane 1: mathematics of P2 (final review)

Reviewer: lane 1 (mathematics), read as a referee in difference sets and character theory.
PDF: `P2-review.pdf` (125 pages). Sources read: `papers/P2/sections/introduction.tex` (for the statements it
repeats), `preliminaries.tex`, `counting.tex`, `characters.tex`, `primeonce.tex`, `fielddescent.tex`,
`multipliers.tex`, `lines.tex`, `constructions.tex`, `technical.tex` (Appendix A), `appendix.tex` (Appendix D), the
figure sources `figures/halving.tex` and `figures/ma-noncyclic.tex`. Lean read (not built) in
`problems/signed-difference-sets/lean/SignedDifferenceSets/`. Scripts: folder `lane1-mathematics/` next to this file
(Python 3 with numpy, and PyMuPDF for `fig1_halving.py`; run them with `PYTHONPATH` set to that folder, from a short
working directory, because of the Windows path length; `leanstmt.py <lean dir> <names>` prints Lean statements).
Earlier reviews consulted for "already decided": `reviews/_reviews.md` (R137 to R159) and the last blocks of
`papers/P2/drafts/review-decisions.md`.

Numbering below is the PDF's (Section 2 starts on page 6, Appendix A on page 76).

## Verdict

The mathematics of Sections 2 to 9 holds. I re-derived every proof in these sections line by line and found no false
statement, no proof gap and no step that uses something neither proved nor cited. Every numerical example and every
printed set was recomputed by my own scripts and is correct, as are three claims marked "not formalized" or
"computed" that I could test independently (Bose's sets for Theorem 9.6, the Singer construction of Section 9.5,
and both exhaustive cyclotomic searches behind Proposition 9.12). In Appendix A the sample, including the two daggered
statements, also holds. I compared about 70 numbered statements with their Lean theorems. All of them match the
printed hypotheses and conclusions, or have a stronger form. Where the form differs, Appendix D says so. What remains
are a few places where a step needs one more sentence, and notational slips.

Counts: wrong 0, overclaimed 0, unclear or unidiomatic 3, minor 3.

## Findings

### Wrong

None.

### Overclaimed

None.

### Unclear or unidiomatic

**U1. The claim "n = p forces 3 <= w <= p - 2" after Theorem 6.7 has no argument.**
PDF p. 36; `sections/fielddescent.tex` l. 216-217.
The text says that for a set in a group of order pw the second statement of Theorem 6.7 "also follows from
Corollary 5.7, since n = p forces 3 <= w <= p - 2 (not formalized)". The claim is true, but it is not obvious. A
referee would have to rebuild it. From s^2 = p(1 + lambda w) one gets p | s, so 1 + lambda w = p m^2. The bounds
|s| <= k <= v then give w = m + 1 for m >= 2 and lambda w = p - 1 for m = 1, so w divides p - 1 in all cases. The case
w = p - 1 is then excluded only because |V| is even, which by the remark in Section 5.2 makes n a square. Also
w >= 3 holds only because w is a multiple of the odd prime e. Without these steps the sentence looks like an
unsupported assertion, and the one step that excludes w = p - 1 lives in another section.
Proposed fix: "..., since n = p forces w to divide p - 1 (from s^2 = p(1 + lambda w) and |s| <= k <= v), w is a
multiple of e >= 3, and w = p - 1 is even, which would make n a square (Section 5.2) (not formalized)."

**U2. The remark after Theorem 4.8 speaks of "h_0" for a translate.**
PDF p. 17; `sections/characters.tex` l. 189-192.
"If a multiplier t ... fixes a translate a~ of the contraction to a quotient H~ that maps onto H, then t fixes h_0,
since the image of a~ in H is bH + epsilon q[h_0]". The image of a~ in H is a translate of the contraction a, so its
point h_0 differs from that of a by the translation. As written, the sentence says that t fixes the h_0 of a itself,
which is false in general. The intended statement is true.
Proposed fix: "..., then t fixes the point h_0 of the image of a~ in H, which has the form bH + epsilon q[h_0]
(not formalized)."

**U3. The case p = 2 in the proof of Theorem 8.2.**
PDF p. 49; `sections/lines.tex` l. 74-77.
"So delta = +-1 (mod p), and we may take delta = +-1 ... For delta = -1 one coefficient of Y is q + p - 1 > cp, which
is excluded. Hence delta = 1". For p = 2 the residues 1 and -1 coincide, and the two normalizations describe the same Y
(coset sums q - 1 and q + 1). Then "delta = -1 is excluded" also excludes the case kept as delta = 1. The theorem is
still true for p = 2: either Y has the coefficient q + 1 > 2c, or the final congruence q + 1 = 0 (mod 2) fails. But
the case split as written does not say this.
Proposed fix: add after "Hence delta = 1": "(For p = 2 the two choices give the same coset sums, and the hypothesis
cp < q + 1 already excludes them.)"

### Minor

**M1. Notation in Example 6.5.** PDF p. 34; `sections/fielddescent.tex` l. 121. The definition of F(u,n) above it
(l. 32-37) calls the modulus m_q, but the example writes "mu_11 = 20". Proposed fix: "m_11 = 20".

**M2. Lemma 4.3 has the hypothesis n != 0, which its proof does not use.** PDF p. 15; `sections/characters.tex`
l. 54-76. The inequality holds without it (it is the Bhatia-Davis bound). Appendix D explains that the Lean form needs
coset sums that are not all equal, "as n != 0 gives", so the hypothesis is there for the formal statement. A reader may
wonder where it is used. Proposed fix: either drop "and n != 0" or add "(n != 0 is used only in the Lean form; see
Appendix D)".

**M3. The proof of Theorem 7.11 appeals to "the argument of Theorem 7.10" for primes q | v.** PDF p. 44;
`sections/multipliers.tex` l. 403-407. Theorem 7.10 is stated for v_q(v) = 1, while Theorem 7.11 needs all v_q(v)
(the exponent is max(0, v_q(n) - v_q(v))). The argument carries over word for word: sigma_t fixes every prime above q,
and Fourier inversion loses v_q(v) powers of q. Lean (`JohnsonA.pow_dvd_W_of_isGood`) proves the general form.
Proposed fix: "... and by the argument of Theorem 7.10, which loses v_q(v) powers of q, for q | v".

## Checked and found correct

### Proofs re-derived (Sections 2 to 9, all numbered statements)

Section 2: Results 2.2, 2.3, 2.5 (including the parity of k - sum|a(h)|), Lemma 2.6, Results 2.7 and 2.8 (both
group-ring identities recomputed by hand), Result 2.10 (McFarland's argument checked for arbitrary D in Z[G]),
Corollaries 2.11 and 2.12 (the unique translate with sum D(x)x = 0), and identities (2.4) and (2.5).
Section 3: Theorem 3.1 and the remark that lambda is even when v is even, Corollary 3.2, the bound v >= k + sqrt(k) + 1,
Theorem 3.4 (both inequalities, including the double count sum_y f_y^2 = e sum_{g in E} c_-(g)), the case k_- <= v/e,
Proposition 3.6 (a) and (b) (the mod-4 argument, Fourier inversion, and lambda = -1), the paragraph on Result 3.7
(Delta = n, the parameters (243, 242, 161)).
Section 4: Corollary 4.2 and the elementary proof for j = 1 (Frobenius in F_p[H]), Lemma 4.3, Corollary 4.5,
Corollary 4.7 (a) and (b), Theorem 4.8 (the pair count N - 1), Corollary 4.10 and the bound p^b <= 2c, Proposition 4.11,
Theorem 4.12, Proposition 4.13 (a) to (c), Proposition 4.14 and the cyclic-Sylow corollary, Corollary 4.15,
Theorem 4.16 (a) and (b), Lemma 4.18 and the bound n/p^{2b} on non-constant cosets, Theorem 4.19 (the minimum of
p^2 sum t_x^2 - p l^2 and its equality case), Theorem 4.21 (a) to (c), Theorem 4.22 (a) and (b) (the pi-adic
valuations, the case of odd e, and the pairing of conjugate characters for p = 2), Theorem 4.24 (the sign step, the
Frobenius step, the trace pairing giving +-3, and Parseval), and the remark that the cube bound depends on p alone
(invariance of v_3(xy(x - y)) under the unit group and conjugation).
Section 5: Corollary 5.2, the lifting of characters, Theorem 5.3, Remark 5.4 (all four counts), the reduction to
G = Z_p x V and the remark on p, |V| and self-conjugacy, Theorem 5.6 (both alternatives, the Frobenius step and Fourier
inversion over F), Corollary 5.7 (the group of periods), Corollary 5.9, Theorem 5.10 (a) and (b).
Section 6: Lemma 6.2, Corollary 6.3 (including that one t per prime q suffices, since all such t restrict to the same
generator of Gal(Q(zeta_{d_i})/Q(zeta_{d_{i+1}}))), the counterexample for 4 | d_i, Theorem 6.4, the remark that every
F of Corollary 6.3 works for gcd(u,n) = 1 (induction on the kernels), Result 6.6 (the odd order removes the sign),
Theorem 6.7 (both cases, the trace split, the geometric sums, and the final contradiction e | 1 or 2).
Section 7: Corollaries 7.2 and 7.3, the paragraph on McFarland's M', Lemma 7.9 (including g in (t - 1)G), Theorems 7.10,
7.11 (the bound -beta), 7.12 and Remark 7.13, Proposition 7.8, the remark on the Paley set, Propositions 7.15 and 7.16
(the inequality (a - b)^2 <= 1 + 3nu(a) + 3nu(b) on all nine pairs).
Section 8: Lemma 8.1, identity (8.1), Theorem 8.2, Theorem 8.4 (reduction to G = Z_p^2 x V, the owners, Parseval and
Fourier inversion on Z_p^2, and the final formula for k), Proposition 8.5 (dagger; all five steps, including the trace
decomposition, the values of T_a, the count sum_x sigma(x,r)^2 = 7(N - 24 mu), and Steps 4 and 5), Corollary 8.8
(the kernel of kappa, and that epsilon = 1 can be taken also for p = 2), Theorem 8.9 (the Gauss sum argument, the
shift, the shape, and the count for p >= 11), and the remark that lambda = 0 and p >= 7 give A = 0.
Section 9: Theorem 9.2 (a) to (d), Corollary 9.3, the equivalence of cross-constancy with (9.1), Corollary 9.5 (the
NL parameters and n = 4^{m-1}), Theorems 9.6 and 9.7 (all four elements), Theorem 9.8 (a) to (c), Proposition 9.10
and its eigenvalue form, the Singer construction of Section 9.5, and the cyclotomic-number formula in the proof of
Proposition 9.12 (rederived: the coefficient at x in C_m is sum eps_i eps_j (j - m, i - m) + eps(eps_m + eps_{m+4f})).

### Numerical examples and printed sets recomputed (scripts in `lane1-mathematics/`)

All by group-ring products D D^(-1) = n + lambda G (helper `sds.py`; cyclic cases by FFT with integer rounding).

- `sec2to4_examples.py`: Examples 3.3, 3.5, 4.17, 4.23, 4.25 (both cases), the Paley bounds after Theorem 4.24
  (n = 7, w = 1, r = 3; n = 61, w = 2, r = 5), the self-conjugacy facts of Theorem 4.12 (5 mod 13 and 2 mod 65 yes,
  5 and 2 mod 195 no). Example 4.20: the (9,8,-1) set is an SDS, chi(D) = +-3 omega^i for all eight nontrivial
  characters, every coset of each of the four subgroups of order 3 has non-congruent coefficients, and the printed
  four-coset decomposition equals D. The claim after Example 4.20 that on Z_3^2 the elements with all nontrivial
  character values divisible by 3 span the same lattice as the cosets of the subgroups of order 3: confirmed (both
  have 729 classes modulo 3 Z^9, and the cosets lie in the lattice).
- `fig1_halving.py`: Figure 1 read from the PDF glyph positions: D has parameters (54,38,2), s = 12; Z is (27,10,1),
  T is (27,9,0), supports disjoint, D(0,y) = Z + T and D(1,y) = Z - T.
- `sec7_sets.py`: Proposition 7.4 (a) (Table 2): (343,99,1), s = 21, the contraction b as printed, 2 not a multiplier up
  to sign; (b): A is (7,4,0), B is (13,9,0), D is (91,36,0), neither 2 nor 3 a multiplier up to sign, the zero sets of
  A, A^(3), B, B^(2) as printed, A^(2) = A, B^(3) = [12]B. Johnson's G - 2E: (13,13,1), s = 5, 2 not a multiplier.
  Proposition 7.5: P and N disjoint, (285,213,17), s = 71, 17 a multiplier, 7 and 2 not (up to sign), D(1) = 1,
  D(7) = -1, D(2) = 0, v - 2s + lambda = 160. Proposition 7.6: (217,112,12), s = 52, 5 a multiplier, 2 not,
  38^5 = 5 mod 217, D(3) = -1, D(6) = 1. The M-set claims after Proposition 7.6 (2, 7 not in M(196,285); 7 in M(49,285);
  2 and 5 not in M(100,217); 2, 3 not in M(36,91)). Proposition 7.7: (a) (36,11,2), s = 9, D^(-1) = [(2,4)]D,
  2^{s_1} = 4; (b) (64,22,6), s = 20, D^(-1) = D, 2^{s_1} = 16. Example 7.17: T = powers of 11 (all = 1 mod 5),
  F = 95 free elements, exactly the multiples of 5, F + 3(k - |s|) = 101 < 242, 2F = 190.
- Examples 5.8, 5.11 (including 13^5 = 4 mod 69, 3^3 = 4 mod 23, the orbits of 4 on Z_23 and the weight list
  {0, 11, 12, 23}), 6.5 (11^j = 1 + 10j mod 100, 4840 > 4000, and F(100,121) = 20 giving n <= 200), 6.8, 8.3 (the
  coset sums (17,...,17,10) satisfy all conditions of Result 2.5 on Z_7), the lambda list after Proposition 8.5
  (0, 3, 11, 20, 36, 51, 75, 96, 128: recomputed): by hand and in `sec9_constructions.py`.
- `sec9_constructions.py`: Example 9.9 (Z and T as printed are (27,10,1) and (27,9,0), disjoint, and the doubled D is
  (54,38,2); they are exactly the Z and T of Figure 1). Bose's relative difference sets built in GF(Q^2) and projected:
  R - N gives (20,11,2), (51,19,3), (104,29,4), (300,55,6) in the cyclic groups, as stated after Theorem 9.6 (not
  formalized there). G - 2R - N for Q = 9 in Z_80 gives (80,72,36). The Singer construction of Section 9.5 for
  q = 7, 13, 19 gives (19,13,6), (61,49,36), (127,109,90), as the formula says.
- `lehmer_search.py` (independent re-run of the search in the proof of Proposition 9.12, dagger): all 3^9 signed
  unions for every prime p = 1 mod 8 up to 10^5, through cyclotomic numbers of order 8 computed from discrete logs,
  normalized under negation, shift and change of primitive root. Nontrivial sets occur exactly at p = 73, 89, 601, 1289,
  4201, 26041, 87641, and in each case they are exactly those of (a) to (e) of the statement (0 mismatches).
- `lehmer_gfq.py` (the last sentence of Section 9.5): the same search over GF(q) for every non-prime prime power
  q = 1 mod 8 up to 10^5 (77 fields). Apart from parameters (q, q-1, -1) and the trivial elements, sets occur only at
  q = 9 (parameters (9,1,0), (9,8,7), (9,9,5): translates of trivial sets), q = 25 ((25,12,1)) and q = 361
  ((361,316,141)). This confirms the sentence that R139 had found false in an earlier form.
- Appendix A examples by hand: A.7 ((27,14,5) and (27,9,0), coefficient sums 12 and +-3), A.36 ((90,18,2): z = 2
  mod 4, sum >= 40 > 36; (90,72,8): z = 4 mod 8, 12 > 10), the Z_140 paragraph after Proposition A.28 (71x = x + 70
  for odd x, S u (S + 70) = the even elements, 11^3 = 71 mod 140, the three parameter sets), Proposition A.4
  (s = 198, |E| = 22, beta/4 = 2), Theorem A.5 (s = 216, d = 10, k_- = 15, mu' = 6, sum_{C != R} z_C^2 = 16w - w^2,
  and the enumeration that leaves w = 0 or w = M = 8).

### Appendix A, sample (every third statement and both daggers, plus others)

Re-derived and correct: A.1 (planar zero sets), A.2 (minus points for k = v - 1), A.3, A.4, A.5, A.6 (marked counts),
A.8 (coset-type weights), A.10 (normal form along P), A.12 (mass of a fibre), A.15 (parity from several cyclic
quotients), A.18 (one nonzero difference), A.19 (alternatives modulo p), A.20 (dagger: only its use for n = p on Z_pe,
with B = 0, checked against the statement as quoted), A.21 (confinement), A.22 (levels, including
1 + t + ... + t^{p-1} = p mod u), A.24 (fibre residues and the remark after it), A.27 (quadratic Gaussian periods), A.30
(one non-constant coset per line, including the step that e_y is constant except at one point), A.32 and A.33
(channels on Z_p x Z_r), A.34 (dagger: (a) with gamma^2 = +-p and the two square conditions; (b) from Arasu-Ma
Prop. 2.3 and (A.4)), A.36, A.39 (b) (the two numbers are 8 beta(0,y) and 8 beta(1,y)), A.42 (normal form over a
2-group). Not read in detail: A.9, A.11, A.13, A.14, A.16, A.17, A.23, A.25, A.26, A.28 (beyond the Z_140 example),
A.29, A.31, A.35, A.37, A.38, A.40, A.41, A.43.

### Statements compared with Lean (about 70; same hypotheses and conclusion unless noted)

Read in the Lean sources; names from Appendix D. "Stronger" means the Lean form implies the printed one.

- Section 2: Result 2.2 `IsSDS.sum_sq`; 2.3 `IsSDS.translate`, `IsSDS.neg`; 2.5 `abs_contract_le`,
  `IsSDS.contract_autocorr`; Lemma 2.6 `IsDS.isSDS_fold` (on ZMod 2 x H; general via `hasSDS_fold_of_addEquiv`);
  Result 2.7 `IsPDS.isSDS_minusZero` (`IsPDS` includes -P = P and 0 not in P); 2.8 `General.IsPDS.isSDS_twoPMinusG`;
  2.10 `exists_translate_fixed_of_autocorr'` (stronger: one translate for all t); Cor. 2.11
  `IsSDS.exists_translate_fixed'`; 2.12 `IsSDS.exists_translate_fixed_contract'`.
- Section 3: Thm. 3.1 `IsSDS.exists_zeros_of_parity`; Cor. 3.2 `IsSDS.odd_card_zeros_pairs`,
  `existsUnique_zeros_of_planar`, `zeros_autocorr`; Thm. 3.4 `General.complement_bounds` (Int division is the floor);
  Prop. 3.6 `General.IsSDS.dvd_of_oneZero`, `General.IsSDS.skew_of_oneZero` (without n > 0: stronger),
  `IsSDS.sum_eq_zero_or`.
- Section 4: Cor. 4.2 `IsSDS.contract_congr_pow` (self-conjugacy as p^i x = -x, i > 0; equivalent); Lemma 4.3
  `boxOk_of_congr` with `BoxOk` (the inequality with l_- = -floor((c + t_0)/q) is exactly the printed one; the Lean form
  needs non-constant coset sums, as Appendix D says); Cor. 4.5 `SelfConjValue.exists_prim_eq_ram` (on Z_d, as
  Appendix D says; the condition "q^a | d and -1 = q^e mod d/q^a" is equivalent to self-conjugacy); Cor. 4.7
  `DividedDescent.IsSDS.isSDS_of_contract_eq` (a), `isSDS_divided` (b); Thm. 4.8 `Rigid.eq_rigid`,
  `FibreBlock.IsSDS.rigid_fibres`; Cor. 4.10 `General.ma_dvd_contract_sub`, `General.ma_le`; Prop. 4.11
  `General.ma_comb`; Thm. 4.12 `cw195_100_not_hasSDS`; Prop. 4.13 `General.ma_exists_divided`; Prop. 4.14
  `General.ma_dvd_lam_mul` and the sentence after it `General.IsSDS.prime_dvd_lam_of_cyclic_sylow`; Cor. 4.15
  `General.ma_mod8`; Thm. 4.16 (a) `hasSDS_half_of_parity` with `IsSDS.exists_halving_params`, (b) `halves_of_isSDS`
  with `exists_halves_params`; Lemma 4.18 `FibreBlock.sum_prim_sq`; Thm. 4.19 `General.block`; Ex. 4.20
  `Tests.MaNonCyclic.sds981_eq_subgroup_sum` and neighbours; Thm. 4.21 (a) `not_hasSDS_of_realChars` (as a test, as
  stated) and `General.exists_sq_of_two_quot`; Thm. 4.22 `General.sylow_odd_quot` (min(t, (e+1)/2) = ceil(e/2)),
  `General.sylow_two_not_dvd_quot`; Thm. 4.24 `General.cube_rule`.
  Note, not a defect: in `ma_dvd_contract_sub`, `ma_mod8` and `halves_of_isSDS` the hypothesis "p^i x = -x on K" admits,
  for p = 2, a factor K with elements of order 2, so the Lean forms are slightly more general than the printed
  hypothesis "p does not divide |K|" (or "|K| odd").
- Section 5: Cor. 5.2 `IsSDS.charSum_mul_charSum_neg`; Thm. 5.3 `IsSDS.wilbrink_two`; Rem. 5.4
  `WilbrinkQuot.IsSDS.w2q_counts` (stronger: also the self-conjugate alternative); Thm. 5.6 `General.slice_lemma`;
  Cor. 5.7 `Slice.not_hasSDS_of_large_prime`; Cor. 5.9 `General.slice_weights`; Thm. 5.10 (a)
  `General.ruleR_multiplier`, (b) `General.ruleR_slices_fixed` (slices fixed, which is equivalent as t acts as
  (j, y) -> (j, ty)).
- Section 6: Lemma 6.2 `FieldDescent.totient_mul_le_of_chi`; Cor. 6.3 `IsSDS.totient_mul_le_of_chain` with
  `DescentStep` (conditions (a) to (c) as printed; Lean asks only "Odd p" for the step, not that p be prime, so it is
  stronger); Thm. 6.4 `IsSDS.totient_mul_le`; Result 6.6 `IsSDS.exists_translate_fixed_of_prime`; Thm. 6.7
  `General.no_autocorr_inertia`.
- Section 7: Cor. 7.2 `General.IsSDS.exists_translate_fixed_contract_selfConj`; Cor. 7.3
  `MF.exists_multiplier_of_partial`; Prop. 7.8 `IsSDS.dvd_card_and_dvd_sum`; Lemma 7.9 `General.pointmass`;
  Thm. 7.10 `General.exists_fixed_of_ramified_one`; Thm. 7.11 `JohnsonA.IsSDS.exists_fixed_of_johnsonM` with
  `beta` and `johnsonM` (`IsGood` = "t or -1 is a power of q modulo the q'-part of exp G": as printed); Thm. 7.12
  `General.exists_fixed_of_defect` (stronger: t is a multiplier of D itself); Rem. 7.13
  `General.exists_fixed_of_ramified`; Prop. 7.15 `RuleQ.mul_le_unforced`; Prop. 7.16 `IndexQ.two_mul_le_forced`,
  `IndexQ.two_mul_le_forced_minus`.
- Section 8: Lemma 8.1 `TomographyFlat.sum_contract_flat`; Thm. 8.2 `Tomography.not_hasSDS_sq` (s and q enter as free
  integers with s^2 = k + lambda(v - 1) and s = pq; negative q makes the hypotheses empty, so equivalent); Thm. 8.4
  `General.IsSDS.k_eq_of_lineBlocks` (the hypothesis "every nonzero element of K lies in the kernel of exactly one
  psi_j" is `bracket cls y = p^2 [y = 0]` on K; I checked that the two are equivalent); Cor. 8.8
  `IsSDS.exists_channel_twist` (without p not dividing w: stronger); Thm. 8.9 `General.exists_x0`.
- Section 9: Thm. 9.2 `Transfer.card_sq_mul_sum` (a), `Transfer.isSDS_comp_symm` (b),
  `Transfer.hasSDS_of_quotientEquiv` (c), `Transfer.hasSDS_of_flat` (d); Cor. 9.3 `Transfer.sub_le_card_sq`; Thm. 9.6
  `IsRDS.exists_isSDS_rMinusN_affine_iff_sq` (k fixed to q + n, which disjointness forces), `isSDS_rMinusN_affine_sq`;
  Thm. 9.7 `IsRDS.isSDS_rMinusN_semiregular`, `isSDS_gMinusTwoRMinusN_sq`; Thm. 9.8 `isSDS_double` (the condition on
  (1 - [u]) T T^(-1) as a difference of autocorrelations); Prop. 9.10 `isSDS_skewMinus`.

No Lean statement I read is weaker than its printed statement without Appendix D saying so.

### Items recorded as fixed or decided earlier, checked in this PDF

R142's missing hypothesis p not dividing |V| in Theorem 8.4: present. R140's n != 0 in Result 2.10: present.
R150's remark after Proposition A.22 (all y_g equal under gcd(n,w) = 1, not formalized): present and correct.
R139's false sentence on the cyclotomic search: now reworded, and the new wording is true (see `lehmer_gfq.py`).

## Not covered

- Section 1 and Sections 10 to 12, and Appendices B to D except as needed for the Lean comparison (other lanes).
- The generated tables (Table 3 of non-multipliers and the counts \exMultPop, \exMultFail, \exMinusOne and so on in
  Section 7.2 and 7.3) and every claim about the stored sets ("A computation over the ... sets"): the stored sets were
  not loaded.
- Computed claims I did not reproduce: the coset-sum counts in Section 4.2 ("On no proper quotient do they exclude ..."),
  the integer-count remark after Proposition A.6 ((320,306,162)), the Z_140 search behind Proposition A.28, the search
  of Example A.7, the pieces of Example 9.4 (not printed), the sets (343,199,3) and (343,247,51) in Z_7^3 cited after
  Proposition 8.5, Example 9.11 (Paley's set minus the Berlekamp-van Lint-Seidel set; only the parameters were
  checked).
- Results quoted from other papers (Results 2.7, 2.8, 2.10, 3.7, 4.1, 4.4, 4.6, 4.9, 5.1, 6.1, 6.6, 7.1, 8.7, A.20) were
  checked for internal consistency and for their use, not against the sources (lane 2). The definition of F(u,n)
  in Section 6.1 was not compared with Tan's Definition 2.10 for the same reason.
- Appendix A statements listed above as "not read in detail".
- No third-party paper was opened.
