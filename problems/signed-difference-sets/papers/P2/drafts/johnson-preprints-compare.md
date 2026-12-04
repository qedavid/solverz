# P2 against Johnson's preprints of 2026-12-04

Written 2026-12-04 by a Claude session (read only; nothing of Johnson's was run; no download). Status: complete
for Sections 3 to 9 and Appendix A of P2.

## Sources

- **J-P3**: A. J. Johnson, "Nonexistence criteria for signed difference sets", Zenodo preprint,
  DOI 10.5281/zenodo.24769058, version of 4 December 2026 (30 pages), with `p3-supplement.zip` (its `main.tex`,
  `CLAIMS.md`, `AI-USE.md`, and the dataset file `release/sds-2026-11-v1.1.zip`, SHA-256 pinned by him).
- **J-P2b**: A. J. Johnson, "Two-layer signed difference sets from Paley schemes and pencil transversals",
  Zenodo preprint, DOI 10.5281/zenodo.24768978, version of 4 December 2026 (55 pages).
- **J-P1** ("Signed difference sets with k - lambda = 36 in the non-cyclic abelian groups of order 135",
  DOI 10.5281/zenodo.24768831) and **J-P4** ("Evidence and provenance for a signed difference set dataset based on
  Gordon's table", DOI 10.5281/zenodo.24769116): skimmed for overlaps only.
- **J-data**: his dataset, concept DOI 10.5281/zenodo.24543367; v1.0 10.5281/zenodo.24543368 (2026-11-25), v1.1
  10.5281/zenodo.24643024 (2026-11-29). "J-data v1.1 `f`" means the docstring of function `f` of its
  `check_exclusions.py` (read from the copy nested in `p3-supplement.zip`; line numbers of that file). Whether
  v1.0 already had a docstring is not known (v1.0 is not on file), so v1.1 (2026-11-29) is the safe date.
  `scratch/lit-johnson-v12/sds-2026-11-v1.2.zip` is a v1.2 whose `.zenodo.json` gives publication date
  2026-12-04 (89 more exclusions); its DOI is not in the files.
- Our record of his earlier work: `reviews/R119.md`, `reviews/R131.md`.
- P2: `papers/P2/sections/*.tex`; numbers from `papers/P2/build/main.aux` (build of 2026-12-04 22:17).

All four preprints say AI systems wrote them and no person has checked any proof. J-P3 and J-P1 compare
themselves with solverz at b6867622 and credit us in many places (checked below).

## How "first public" is dated

Our public record is what `origin/main` held after each push (`git reflog show origin/main`):

| push (CET) | origin/main | what it made public |
|---|---|---|
| 2026-11-06 to 2026-11-16 | d7df481c ... 56d27302 | claims and Lean in steps (C8 from d7df481c, 2026-11-06, per R119) |
| 2026-11-19 03:16 | b6867622 | claims C1 to C47 (C31 not yet), ideas I1 to I25, most of their Lean; the commit Johnson's census cites ("HEAD on 2026-11-28") |
| 2026-12-04 17:58 | ef1a05f5 | claims C48 to C119, reviews to R136, the P2 draft, and Lean added after 11-19 (for instance `MaCosetCounts.lean` of C46, `Rigid.lean`, `Transfer.lean`) |

Nothing of ours was pushed between 2026-11-19 03:16 and 2026-12-04 17:58. Claim dates below are the commits that
added `claims/Cn.md` (`git log --diff-filter=A`); Lean dates the commits that added the files named in the claim.
Johnson: J-data v1.0 2026-11-25, v1.1 2026-11-29; the preprints 2026-12-04 (PDFs built 18:00 CET, two minutes
after our push). So: claims up to C47 are ours first by 2026-11-19 at the latest; for C48 and above our first
public record is 2026-12-04 17:58, after J-data and on the same day as the preprints.

## Verdicts

a = not in his preprints; a* = not in his preprints, but in J-data (dated there); b = also in his work;
c = his is stronger or more general. "Form of Result X" marks P2 corollaries that formalize a quoted result.

### Section 3 (counting)

| P2 | statement | his matching result | verdict | first public | credit P2 should use |
|---|---|---|---|---|---|
| Thm 3.1 | v odd, lambda even: every g != 0 is a difference of two zeros; d(d-1) >= v-1 | J-data v1.1 `hole_parity` (l. 258), same statement; J-P3 Lemma 6.1(i) (p. 10) is the other parity case (v = lambda mod 2) of the same mod-2 identity | a* | ours: C8 claim and `Parity.lean` 2026-11-06, public 2026-11-06 (R119) / 11-19; his 11-29 | none needed. Note: J-P3 (p. 11) and J-P4 (p. 8) credit the identity to the ProofXiv notes of 16 and 19 Nov and not to C8, which was public earlier |
| Cor 3.2 | the equality case, planar zero set | none | a | ours | none |
| Ex 3.3 | none in Z47 with (47,41,20) | none | a | ours (N318, 2026-11-07) | none |
| Thm 3.4 | complement bounds k_-(k_- - 1) <= ...; second inequality | J-data v1.1 `involution_packing` (l. 426): mu >= 0, and mu < 8 gives N <= v/G[2], the case mu' < 8, r = 1, E = G[2] of the second inequality. J-P3 Prop 6.2 (p. 10) is a lower bound on N from G - D mod 4 (different) | a* | special case his (11-29); ours (C48 claim and Lean 11-19, public 12-04) general | "The case mu' < 8, E = G[2], r = 1 of the second bound is in Johnson's dataset [johnson-sds]" |
| Ex 3.5 | none with (54,52,16) in groups of order 54 | none (case first public in J-data v1.0, per P2 census) | a | case: his 11-25 | census already credits |
| Prop 3.6 | one zero: (a) n = 1 mod 4 gives s = 0 or n = m^2, m divides s; (b) n = 3 mod 4 gives lambda = -1, skew | J-data v1.1 `single_zero_skew` (l. 291, proved) = (b); `one_hole` (l. 309, sketched) is close to (a) | a* | both after Delsarte, Goethals and Seidel (P2 credits [dgs71]); his 11-29, ours (C107 2026-11-28, public 12-04) | optional: "(b) is also in [johnson-sds]" |

### Section 4 (characters, Ma's lemma)

| P2 | statement | his matching result | verdict | first public | credit P2 should use |
|---|---|---|---|---|---|
| Cor 4.2 | Turyn's congruence of coset sums (form of Result 4.1) | J-data v1.1 `quotient_coset_sums` (l. 491); J-P3 p. 2 cites [solverz] for the full-group form | a* | ours (C5 2026-11-06, public 11-19) | none |
| Lemma 4.3 | interval bound on coset sums | related only: J-P3 Prop 3.5 (p. 6), a different quadratic bound; J-data `quotient_moments` | a | ours (C14, 11-06/11-19) | none |
| Cor 4.5 | character values eps m zeta^i (form of Result 4.4) | none | a | n/a | none |
| Cor 4.7 | McFarland's descent, signed (form of Result 4.6) | related: J-data v1.1 `descent_block` (l. 2659): equality in (F) gives an ordinary difference set on the quotient | a | ours 12-04 (C94, C117) | none |
| Thm 4.8 | rigidity: congruent coefficients give a = bH + eps q[h0]; the contraction of D has this form | J-data v1.1 `square_pulse` (l. 606, "proved here"): the image is b Q plus one pulse eps m, same hypotheses (n = m^2, gcd(u,m) = 1, primes of m self-conjugate) | a* | **his first**: 11-29; ours: C54 claim and `Rigid.lean` 2026-11-19 (after the 03:16 push), public 12-04 | add: "for signed difference sets also in Johnson's dataset [johnson-sds] (checker function `square_pulse`), found independently" |
| Cor 4.10 | Ma's lemma for coset sums, p^b <= 2c (form of Result 4.9) | J-P3 Lemma 3.1 (p. 5) and Lemma 4.1 (p. 7, p^a <= 2h), both crediting our C21 | b | ours (C21, `MaLemma.lean` 11-06, public 11-19) | none |
| Prop 4.11 | Ma with extra self-conjugate primes: p^b prod q_i^{j_i} <= 2c | J-data v1.1 `cyclic_prime_power_width` (l. 571): the case K = 1 (cyclic p-power quotient), with the sharper right side min(h,P) + min(h,N) | a* | ours (C29, 11-09/11-19) | none |
| Thm 4.12 | no CW(195,100) | none | a | ours | none |
| Prop 4.13 | divided contraction at levels 1 and 2 (relations, box, parity), (c) extra primes | J-P3 Lemma 3.2 and Thm 3.3 (pp. 5 to 6): the same at every level j <= min(a,e); credits our C21, C26, C33, C34, C36, C39 for j = 1, 2. J-data v1.1 `descent_congruences`, `descent_bound` (l. 980, 1004) | b, c | levels 1, 2 ours (C34, C36, Lean 2026-11-10, public 11-19); every level: his (11-29, proof), our I22 stated it without proof (11-19). (c) ours only | "Johnson [J-P3, Lemma 3.2, Thm 3.3] carries (a) and (b) to every level j" |
| Prop 4.14 | p divides lambda c if H != Z_p | J-P3 Thm 3.3(C) (p. 6): p^j divides lambda h at every level; credits C33 | b, c | ours (C33, `MaEdge.lean` 11-09, public 11-19) | as for 4.13 |
| Cor 4.15 | 8 divides 2s - (k + lambda(2c-1)) when 4 divides n | J-P3 Thm 3.3(C) parity clause (p. 6), every p and j; credits C26 at j = 1 | b, c | ours (C26, 11-06/11-19) | as for 4.13 |
| Thm 4.16 | halving: (a) D(x+h) = D(x) mod 2 gives an SDS on G/<h>; (b) split form Z +- T | J-P2b Thm 6.6 (DB, p. 30): f is an SDS iff A on G/<z> is one with (n/4, lambda/2) and BB^(-1) = (n/2)(1 - z); its "only if" contains (a) | b | (a): both 2026-12-04 (ours in the P2 text from 2026-11-27); (b): ours first (C37, `Doubling.lean` `halves_of_isSDS` 2026-11-10, public 11-19) | at (a): "also in Johnson [J-P2b, Thm 6.6] (as one direction of an equivalence)" |
| Ex 4.17 | none with (72,48,12) in Z72 | none | a | ours (N941) | none |
| Lemma 4.18 | sum of (p a(h) - S(h))^2 = p(p-1)n | J-P3 Lemma 4.1 proof (p. 7), credited to our I24 and C46 | b | ours (I24, C46, public 11-19) | none |
| Thm 4.19 | block structure at n = p^{2r} | J-P3 Lemma 4.1 (p. 7) at N_a = 1 (one two-valued orbit with one deviant coset), needs h < p^a; J-data v1.1 `exponent_zero_count` steps 5 to 6 (l. 849) | b | special case h < p^a: his (11-29); ours general (C57, `FibreBlock.lean` 11-20, public 12-04); the count is ours (I24/C46, 11-19) | optional: "for c < p^r this is also the case N = 1 of Johnson's [J-P3, Lemma 4.1]" |
| Ex 4.20 | Ma's lemma fails on a non-cyclic Sylow subgroup, (9,8,-1) | related only: J-P3 Ex 3.7(ii), 4.6(ii) (pp. 7, 9) show cyclicity is needed for his statements | a | ours (C110) | none |
| Thm 4.21 | quotients of exponent 2, 4, 3 | none | a | ours (C17, C19, C20, 11-06/11-19) | none |
| Thm 4.22 | Sylow divisibility | J-P3 Cor 3.6 (p. 7), "a special case of concurrent work [C22, C33], not claimed"; J-data `sylow_augmentation` (sketched) | b | ours (C22, `SylowTrace.lean` 11-06, public 11-19) | none |
| Ex 4.23 | none with (112,84,20) in Z2 x Z56 | none | a | ours | none |
| Thm 4.24 | cube rule | none | a | ours (C96) | none |
| Ex 4.25 | (243,45,2) in Z3^5, (81,20,1) in Z3^4 | none (cases: N14422 first public in J-data v1.0) | a | census handles | none |

### Section 5 (primes dividing n once)

| P2 | statement | his matching result | verdict | first public | credit P2 should use |
|---|---|---|---|---|---|
| Cor 5.2 | mod-p vanishing (form of Result 5.1) | none | a | n/a | none |
| Thm 5.3 | signed Wilbrink at p = 2 | none | a | ours (C59) | none |
| Rem 5.4 | Wilbrink on an odd quotient | none | a | ours (C95) | none |
| Thm 5.6 | slice congruences for p exactly dividing n | none | a | ours (C69) | none |
| Cor 5.7 | rule P: none in order pw, 3 <= w <= p-2 | related: J-P3 Thm 9.1 (n = q prime dividing v gives v = q), Prop 8.6 | a | ours (C69) | see "results to cite" (Thm 9.1) |
| Ex 5.8 | (77,45,1) in Z77 | none (case first public in J-data v1.0 and 4ndrxxs) | a | census | none |
| Cor 5.9 | rule W, slice weights | none | a | ours (C71) | none |
| Thm 5.10 | rule R: t = 1 mod p, t = p^f mod exp V, t in M(n/p, exp G) is a multiplier of any a with aa^(-1) = n + mu G, p exactly dividing n | J-P3 Prop 8.6 (p. 20): for every quotient, if every prime dividing gcd(n, Q) is light, X^(t) is a translate of X iff t is a square mod each such p (any good t, several light primes, and the converse); J-P3 Thm 8.2(b) (p. 18) at Q = G. J-data v1.1 `coprime_part_multipliers` step (3) (l. 2529) | c | **his first** (11-29; 4ndrxxs `prime_fibre_multiplier` 11-28 for t a power of every prime of n, which P2 cites); ours C73, `Ramified.lean` 2026-11-22, public 12-04 | "Part (a) is the case t = 1 mod p of Johnson's [J-P3, Prop. 8.6] (see also [J-P3, Thm 8.2(b)] and [johnson-sds]), found independently" |
| Ex 5.11 | (69,64,25) in Z69 | none (case first public in J-data v1.0 and 4ndrxxs) | a | census | none |

### Section 6 (field descent)

| P2 | statement | his matching result | verdict | first public | credit P2 should use |
|---|---|---|---|---|---|
| Lemma 6.2 | descent bound phi(u) n <= u F c^2 | none (J-P3 p. 1 says field descent is not used) | a | ours | none |
| Cor 6.3 | Schmidt's F-bound in our form (form of Result 6.1) | J-data `field_descent_bound` (published form) | a | n/a | none |
| Thm 6.4 | F-bound from multipliers | none | a | ours (C27, 11-07/11-19) | none |
| Ex 6.5 | (200,139,18) in Z2 x Z100 | none | a | ours | none |
| Thm 6.7 | inertia: no f in Z[Z_pe] with ff^(-1) = p + mu G; so no SDS with n = p and a quotient Z_pe | J-P3 Thm 9.1 (p. 22): n = q prime dividing v gives q odd, G = C_q and D = +- a translate of the Legendre symbol | c (for the SDS consequence); a (for the statement on integer elements) | SDS consequence: 4ndrxxs first (11-28, cited by P2); ours (C56, 11-20) and his both 12-04 | "For signed difference sets Johnson [J-P3, Thm 9.1] shows more: n = p prime dividing v forces G = Z_p and D = +- a translate of the Legendre symbol" |
| Ex 6.8 | (55,13,2) in Z55 | none (case first public in J-data v1.0, 4ndrxxs) | a | census | none |

### Section 7 (multipliers)

| P2 | statement | his matching result | verdict | first public | credit P2 should use |
|---|---|---|---|---|---|
| Cor 7.2 | translate of a quotient image fixed by t, self-conjugate primes exempt (form of Result 7.1) | J-P3 Lemma 8.1 and Thm 8.2(a) (pp. 17 to 18) at Q_r = 1, credited to our C25 and z31; his also treats Q_r != 1 | b, c | ours (C25, `MultiplierSelfConj.lean` 11-07, public 11-19) | none needed; may add "extended to components on the part of Q at the primes of n by Johnson [J-P3, Thm 8.2]" |
| Cor 7.3 | partial multiplier theorem on a quotient with box c and rigidity of w (form of Result 7.1) | J-P3 Thm 7.4(c) and Prop 7.6(iii) (pp. 15 to 16): rigidity hypothesis on F_t/B for D on G; J-data v1.1 `first_multiplier_theorem` clause (c) (l. 3652) | b | his on G first (11-29); ours (C50 claim 11-19, C87 11-23) public 12-04; neither contains the other (ours on quotients with box c) | "the analogue for D on G is [J-P3, Thm 7.4(c), Prop 7.6]" |
| Prop 7.4 | First Multiplier Theorem fails: (343,99,1), CW(91,36) | J-P3 Ex 7.5(ii) (p. 15): D = G - 2{0,1,4,6} on Z13, (13,13,1), n = 12, p = 2 > lambda = 1, gcd(v,n) = 1, 2 not a multiplier (checked by hand here) | b | both 12-04 (ours C108, 11-29 branch) | add his smaller example; see Contradictions 1 |
| Prop 7.5 | Second Multiplier Theorem fails, (285,213,17) | related: J-P3 Ex 7.5(i) (C6, lambda = 0) fails a different form | a | ours; the set first public in J-data v1.0 (N21455) | none |
| Prop 7.6 | multiplier conjecture fails, (217,112,12) | J-P3 Ex 7.5(ii) is also a counterexample (2 divides 12, gcd(13,12) = 1) | b | both 12-04 | cite J-P3 Ex 7.5(ii) |
| Prop 7.7 | Johnsen's conditions fail | none | a | ours (C109) | none |
| Prop 7.8 | the multiplier -1: m divides v D(x) - s | none | a | ours | none |
| Lemma 7.9 | n_1 divides W and n_1 > v - 2s + lambda give a multiplier | J-P3 Lemma 7.3 and Thm 7.4(a) (pp. 14 to 15): F_t >= -beta, beta = lambda + min(k, v-s) - s <= v - 2s + lambda; J-data v1.1 `first_multiplier_theorem` | c | **his first** (11-29); ours C65, `MultiplierDefect.lean` 2026-11-21, public 12-04 | "a weaker form of [J-P3, Lemma 7.3, Thm 7.4(a)], found independently" |
| Thm 7.10 | second multiplier theorem via G - D | J-P3 Thm 7.4(a) with Lemma 7.2(L) | c | **his first** (11-29); ours 12-04 (C65, 11-21) | "contained in Johnson's theorem [johnson-sds; J-P3, Thm 7.4]", and say his was public first |
| Thm 7.11 | q^{E-1} divides W at a prime with v_q(v) = 1; multiplier if q^{E-1} > v - 2s + lambda | divisibility: J-P3 Lemma 7.2(L) (p. 13) at w = 1 (stated for D; the proof uses only aa^(-1) = n + mu G); his (I), (M) give more at such q; multiplier part: Thm 7.4(a) | c | **his first** (11-29); ours C92, `MultiplierRam.lean` 2026-11-23, public 12-04 | as for 7.10; keep "for any a" as ours |
| Rem 7.12 | the same at a second prime | J-P3 Thm 7.4(a) with Lemma 7.2(L) | c | his first | as for 7.10 |
| Thm 7.13 | Johnson's Theorem A, clause (a) | J-P3 Thm 7.4 (p. 15) with Lemma 7.2(L) and Lemma 7.3; J-P3 also has clauses (b), (c) and the divisors (I), (M) | c (his) | his (J-data v1.1, 11-29; v1.0 not checked) | cite J-P3 Thm 7.4 beside [johnson-sds]; mention (b), (c), (I), (M) |
| Prop 7.15 | forced cosets (rule Q) | none | a | ours (C91) | none |
| Prop 7.16 | forced zeros | none | a | ours (C104, C105) | none |
| Ex 7.17 | (475,238,117) in Z475 | none (case first public in J-data v1.0) | a | census | none |

### Section 8 (lines and channels)

| P2 | statement | his matching result | verdict | first public | credit P2 should use |
|---|---|---|---|---|---|
| Lemma 8.1 | inversion formula over hyperplanes (ILS) | J-P3 Prop 10.1 (p. 23), credited to our C43 (and Bolker, Ilmavirta) | b | ours (C43, `TomographyFlat.lean` 11-11, public 11-19) | none |
| Thm 8.2 | line sums at n = p^2 | J-data v1.1 `radon_prime_square` (l. 761), sketched, no proof | a* | ours (C44, 11-10/11-19) | none |
| Ex 8.3 | (147,134,85) in Z7 x Z21 | none | a | ours | none |
| Thm 8.4 | line blocks | related sketch only (`radon_prime_square`) | a | ours (C64) | none |
| Prop 8.5 | none with n = 196 in Z7 x Z49 | none in the preprints; J-data v1.0 claims the seven rows (none) without public proof | a | proof ours (C112); verdicts claimed first by him (11-25) | census already credits |
| Cor 8.8 | Tan's theorem in channel form (form of Result 8.7) | related: J-P3 Lemma 8.1, Thm 8.2(a): the multi-component form for t = 1 on Q_r, also from Tan | a | n/a | none |
| Thm 8.9 | signed Arasu and Ma, channel of order p on cyclic G | none | a | ours (C88) | none |

### Section 9 (constructions)

| P2 | statement | his matching result | verdict | first public | credit P2 should use |
|---|---|---|---|---|---|
| Thm 9.2 | transfer of cross-constant sets | J-P2b Thm 2.5 (BS) and Cor 2.6 (Transfer) (p. 5): blocks with every non-principal character of K non-zero on one block, transfer when K and G/K are isomorphic; = our (b), (c). Our (d) (only N' isomorphic to N) is more general | b | same day, independent: ours pushed 2026-12-04 17:58 (Lean `Transfer.lean` 2026-11-28), his PDF built 18:00 | "Johnson [J-P2b, Thm 2.5, Cor 2.6] states the same criterion and the transfer of (c), independently" |
| Cor 9.3 | n <= N^2 | none | a | ours | none |
| Ex 9.4 | (243,121,40) in the groups with a subgroup Z9^2, and Z3^3 x Z9 | the sets: J-data v1.0; J-P2b classes them as building sets (class B1) | b | sets: his first (11-25, already credited in credits.tsv) | keep the existing credit |
| Cor 9.5 | NL family | none | a | ours (C12, 11-06/11-19) | none |
| Thm 9.6 | R - N for an affine RDS | none | a | ours (C18, 11-06/11-19) | none |
| Thm 9.7 | R - N, G - R - N for semiregular R; affine combinations | (a) = J-P2b Lemma 6.2 (RB, RA) (p. 28), credited to our C30; (b) not in his | b | ours (C30, 2026-11-09, public 11-19) | none |
| Thm 9.8 | doubling (a) non-split, (b) split, (c) split iff | J-P2b Thm 6.6 (DB) (p. 30): the same construction as an equivalence; its "only if" for the non-split case goes beyond ours; credits our I21 for the split case | b, c | split: ours first (I21 2026-11-07, public 11-19); non-split (a): both 12-04 (ours in the P2 text from 2026-11-28) | "Johnson [J-P2b, Thm 6.6] states (a) as an equivalence" |
| Ex 9.9 | (54,38,2) in Z3^2 x Z6 | none | a | ours (N448, 11-07) | none |
| Prop 9.10 | skew Hadamard set minus a PDS | related: J-P2b Prop 6.5 (A1) (p. 29), skew Hadamard set minus a point | a | ours | none |
| Ex 9.11 | (243,121,40) in Z3^5 | none | a | ours (N14597, 11-07) | none |
| Prop 9.12 | signed unions of octic classes | none | a | ours (C114) | none |

### Appendix A

| P2 | statement | his matching result | verdict | first public | credit P2 should use |
|---|---|---|---|---|---|
| Thm A.1 | planar zero sets | none | a | ours (C60) | none |
| Thm A.2 | minus points for k = v - 1 form a PDS | none (J-data `one_hole` is about Prop 3.6) | a | ours (C68) | none |
| Cor A.3 | full-weight exclusion | none | a | ours | none |
| Prop A.4 | (243,242,161), exponent 9 or 27 | none | a | ours | none |
| Thm A.5 | (256,246,182), 2-rank >= 4 | none (J-P3 Thm 6.6 is for six zeros and three involutions) | a | ours (C49) | none |
| Prop A.6 | marked counts | same per-coset counts as J-P3 Lemma 2.7(ii), (iii) (p. 5) | a | ours (C7, 11-06/11-19) | none |
| Ex A.7 | (54,46,10) in Z3 x Z18 | none | a | ours (N464, 11-19) | none |
| Thm A.8 | coset-type weights with a Farkas certificate | J-P3 Thm 4.4 (p. 8): "a special case of" our C46 (h < p^a) | b | ours (C46 claim 2026-11-11, public 11-19; its Lean `MaCosetCounts.lean` 11-19, public 12-04, as J-P3 says) | none |
| Rem A.9 | Ma's lemma along the tower | J-P3 Lemma 3.2 (p. 5) is the divisibility form along the same tower | b | ours (I24, 11-19) | none |
| Thm A.10 | normal form along P | related: J-P3 Lemma 4.1 | a | ours (C113) | none |
| Props A.11 to A.14 | block programs (owners, mass of a fibre, Z3^3, quotient) | none | a | ours (C57, C61) | none |
| Thm A.15, Cor A.16 | parity from several cyclic quotients | related sketch: J-data `dyadic_height` (sketched) | a | ours (C68) | none |
| Thm A.17 | even coset sums (rule E) | none | a | ours (C89) | none |
| Prop A.18 | one nonzero difference for ff^(-1) = 4^e + mu | the case p = 2, N_a = 1 of J-P3 Lemma 4.1, which needs h < 2^a; ours for any integer f | b | count ours (I24/C46, 11-19); A.18 itself 12-04 (C93) | none |
| Prop A.19 | alternatives modulo p | none | a | ours (C47, 11-19; C55, C62) | none |
| Thm A.21, Prop A.22 | confinement, levels | none | a | ours (C72) | none |
| Thm A.23 | integer channels | none | a | ours (C76) | none |
| Prop A.24 | fibre residues | none | a | ours (C101) | none |
| Prop A.25 | cross-link | none (uses Thm 4.8) | a | ours (C81) | none |
| Prop A.26 | orbit fibres | related searches: J-data v1.1 `multiplier_quotient_profile`, `signed_multiplier_tower` | a | ours (C67, C78) | none |
| Thm A.27 | quadratic period pair | none | a | ours (C97) | none |
| Prop A.28 | split search | none | a | ours (C106) | none |
| Thm A.29 | coset counts on Z3^2 x V | J-P3 Thm 5.1 (p. 9): the same plane count (a plane with sum 6 has at most 6 non-zeros) for Sylow C3 x C_{3^e}, e >= 1, as 6s + k <= 3v + 4 lambda; J-data v1.1 `nine_point_plane` (l. 1050). His group class is larger, our per-plane bounds sharper | b (c in the groups) | **his first** (11-29); ours C70, `LineBudgets.lean` 2026-11-22, public 12-04 | "A related bound from the same count, for Sylow subgroups Z3 x Z_{3^e}, is Johnson's [J-P3, Thm 5.1]" |
| Prop A.30 | ownership | none | a | ours (C75) | none |
| Prop A.31 | line signs (rule D) | none | a | ours (C85) | none |
| Thm A.32 | centre dichotomy on Z_p x Z_r | J-P3 Thm 8.2(b), (c) (p. 18): one heavy prime gives a t-fixed translate or a period mod q of the image; a light prime gives the first; J-data v1.1 `coprime_part_multipliers` | c | **his first** (11-29); ours C84, `CentreDichotomy.lean` 2026-11-23, public 12-04 | "the case Q = Z_p x Z_r of Johnson's [J-P3, Thm 8.2(b), (c)], found independently" |
| Prop A.33 | no channel on Z_p x Z_r (rule T) | related: J-P3 Cor 8.7(A) (p. 21), a different finite system | a | ours (C79, C83, C86) | none |
| Prop A.34 | non-cyclic complements | none | a | ours (C115) | none |
| Prop A.35 | tomography mod 4 on a Z2^2 quotient | J-P3 Thm 8.2(d) binary constraints, credited to our C42, C45 | b | ours (C42, `KleinTomography.lean` 11-11, public 11-19) | none |
| Ex A.36 | (90,18,2), (90,72,8) in Z3 x Z30 | the box (z +- d)/2 is J-P3 Thm 8.2(d), credited to C45 | b | ours (C45, 11-11/11-19) | none |
| Prop A.37 | join for a kernel of order 2 | its box is the half-fibre box of J-P3 Thm 8.2(d) / Cor 8.7(C) (from our C45); the support count is ours | b | ours (C45 11-19; C102 12-04) | none |
| Props A.38 to A.43 | joins for Z2^2, order 8, halved join, odd-fibre split, 2-adic normal form, spike rule | none | a | ours (C74, C90, C98, C99, C80, C100) | none |

## Counts

117 numbered statements of P2 in Sections 3 to 9 and Appendix A (Results, definitions and Remark A.20 left out;
rows above that group several statements count each).

| verdict | count | statements |
|---|---:|---|
| a | 78 | the rest |
| a* | 7 | 3.1, 3.4, 3.6, 4.2, 4.8, 4.11, 8.2 |
| b | 19 | 4.10, 4.16, 4.18, 4.19, 4.22, 7.3, 7.4, 7.6, 8.1, 9.2, 9.4, 9.7, A.8, A.9, A.18, A.29, A.35, A.36, A.37 |
| c | 13 | 4.13, 4.14, 4.15, 5.10, 6.7 (SDS part), 7.2, 7.9, 7.10, 7.11, 7.12, 7.13, 9.8, A.32 |

**His public record first** (credit needed): 4.8 (J-data `square_pulse`), 5.10, 7.3, 7.9, 7.10, 7.11, 7.12,
A.29, A.32 (all J-data v1.1, 2026-11-29, before our 2026-12-04), the special cases in 3.4 and 4.19, the
every-level form of 4.13 to 4.15, and the sets of 9.4 (already credited). In each of these our claim entered the
branch before his v1.0 of 2026-11-25 (C54 11-19, C73 11-22, C50 11-19, C65 11-21, C92 11-23, C70 11-22, C84
11-23), so "found independently" is accurate; "first" is not. **Same day**: 4.16(a), 7.4, 7.6, 9.2, 9.8(a).
**His stronger**: 4.13 to 4.15 (every level), 5.10, 6.7 (for SDS), 7.2, 7.9 to 7.13, 9.8 (converse), A.29 (groups),
A.32. **Ours first and credited by him**: 4.10, 4.13 to 4.15 (levels 1, 2), 4.18, 4.22, 7.2, 8.1, 9.7, 9.8 (split),
A.8, A.35, A.36.

## His results P2 should cite (not stated in P2)

1. J-P3 Thm 9.1 (p. 22), prime norm: n = q prime dividing v gives G = Z_q and D = +- a translate of the Legendre
   symbol. In Section 5's opening (after "by [4ndrxxs] there is none with n/p <= 30") and after Thm 6.7.
2. J-P3 Lemma 7.2 (I), (M) (p. 13) and Thm 7.4(b), (c), Prop 7.6 (pp. 15 to 16): further divisors of F_t at primes
   dividing v (an exact test at a cyclic Sylow subgroup) and the rigidity form. After Thm 7.13.
3. J-P3 Thm 8.2(b) to (d), Prop 8.5, Prop 8.6, Cor 8.7 (pp. 18 to 21): multipliers on the part of a quotient prime
   to n, with the light/heavy alternative. After Cor 7.2 and in Appendix A beside A.32, A.33.
4. J-P3 Thm 3.3, Prop 3.5 (p. 6): descent at every level and the balanced bound r(q - r) <= (q - 1) n/p^{2j}.
   After Prop 4.13.
5. J-P3 Thms 4.2, 4.3, 4.4 (pp. 7 to 8): zero count, support bound (K), (E), moment system. Section 4 and A.8.
6. J-P3 Prop 6.2, Lemma 6.4, Prop 6.5, Thm 6.6 (pp. 10 to 12): G - D modulo 4, cover inequality, six zeros.
   Section 3 (the other counting criterion from G - D).
7. J-P3 Prop 10.2 and Computation 10.3 (pp. 23 to 24): moment forms on F_p^r, gluing on C7^3. After Lemma 8.1.
8. J-P3 Ex 7.5(ii) (p. 15): see Contradictions 1. In Section 7.2.
9. J-P2b Thm 3.6 (H) (p. 10): (3r^2, r^2 + 1, 1) in Z3 x E1 x F for two Paley type schemes of order r. It gives
   sets with the parameters of N1008 (75,26,1) in Z5 x Z15 (ours by generalized cyclotomy, inequivalent per J-P2b
   Remark 3.7, not checked by us), N4989 (147,50,1) in Z7 x Z21 and N35993 (363,122,1) in Z11 x Z33. The rows
   `hcg-blocks` (c = 3 part), `hcg-paley` and `gencyc` of `data/existence/credits.tsv` say "no source found" or
   "not tested"; they should cite it.
10. J-P2b Thm 5.5 (PT) (p. 21): (p^3, p^2 + p + 2, p + 2) on F_p^3 for every odd prime p. Covers N3245 (125,32,7)
    in Z5^3 and N31727 (343,58,9) in Z7^3 (sets first public in J-data v1.0), and N67 (27,14,5).
11. J-P2b Thm 6.1 (PP) (p. 27): covers N628 (63,39,3) in Z3 x Z21 and the five (432,360,36) rows N52643, N52646,
    N52647, N52648, N52651 (sets first public in J-data v1.0).
12. J-P2b Thm 6.7 and Cor 6.8 (TF) (p. 31): cyclic sets from the trace; Cor 6.8 gives N10557 (208,108,8) in Z208
    and N25931 (312,112,12) in Z312 (sets first public in J-data).
13. J-P2b Thm 2.5, Cor 2.6, Thm 6.6: at Thms 9.2, 9.8 and 4.16 (table above).
14. J-P1 Thms A to D (pp. 1 to 2): decides the 15 rows of order 135 with n = 36 on Z3^3 x Z5 and Z3 x Z9 x Z5 that
    P2 lists as open (N4089, N4090, N4093, N4095, N4096, N4098, N4099, N4116, N4117, N4122, N4123, N4155,
    N4156, N4194, N4242), by a written proof not checked by a person; consistent with our N4092 (exists), N4195,
    N4243, N4260, N4261 (none). The census can move them from "claimed, no public evidence" to "proof in a
    preprint".
15. J-P4: where P2 describes the evidence tiers of his dataset (`sections/tables.tex`, the Johnson row).

## Contradictions with P2

1. **P2, Section 7.2, after Prop 7.4** (`sections/multipliers.tex`, the sentence after the proof of
   Prop. `ex:fmt`): "We know no signed difference set with lambda != 0 and gcd(v,n) = 1 that has a prime p | n
   with p > lambda which is not a multiplier." J-P3 Ex 7.5(ii) is such a set: D = G - 2E in Z13 with E = {0,1,4,6}
   (the (13,4,1) difference set) has DD^(-1) = 12 + G, so (v,k,lambda) = (13,13,1), n = 12, gcd(13,12) = 1,
   p = 2 > 1, and 2 is not a multiplier, not even up to sign (E^(2) = {0,2,8,12} is not a translate of E or of
   -E, and s = 5 != 0). Checked by hand here. The sentence must go; Props 7.4 and 7.6 should cite this example
   (it is smaller and has lambda != 0). The same mechanism (G - 2E for a difference set E whose multipliers miss
   a prime of 4 n_E) likely gives more such sets; not checked.
2. No contradiction in mathematics was found otherwise: the four preprints agree with P2's statements and with
   our verdicts on every row compared (J-P1 on order 135; R119 found 0 conflicts with J-data).
3. Literature statements in P2 that his preprints make outdated (not errors of P2 as of its writing):
   `credits.tsv` "no source found" for the c = 3 rows of the block family and for (75,26,1) (see item 9 above);
   the Johnson row of `tables.tex` (now written proofs exist for 15 order-135 rows, item 14).
4. Priority statements in his preprints that differ from our record (P2 need not change; for the record):
   (a) J-P3 (p. 11) and J-P4 (p. 8) credit the support-parity identity to the ProofXiv notes (16 and 19 Nov) and
   not to our C8, public from 2026-11-06. (b) J-P2b (p. 30) says the converse of the doubling and the non-split case
   with lambda != 0 were not found; our C37 (public 2026-11-19, in b6867622) states the converse for Z2 x K with
   |K| odd and 2 self-conjugate (the non-split case is ours only from 12-04). (c) J-P1 (p. 18) dates our verdicts
   on (135,132,96) to 2026-11-06; our census says 2026-11-07. (d) J-P3's remark that C46's Lean file was not in
   b6867622 is correct (`MaCosetCounts.lean` entered 2026-11-19 after the push).

## Bib entries to add

From the Zenodo metadata on file (`sds-2026-11-v1.2/.zenodo.json`: DOIs, resource type "publication-preprint",
creator "Johnson, Addison J.", ORCID 0009-0006-6469-9748) and the title pages of the PDFs (titles, "Preprint,
version of 4 December 2026", AI disclosure). The Zenodo record pages were not opened (no download), so the
record's own version string and publication date are not confirmed beyond these.

```bibtex
@misc{johnson-p3,
  author       = {Johnson, Addison J.},
  title        = {Nonexistence criteria for signed difference sets},
  howpublished = {Zenodo preprint, \url{https://doi.org/10.5281/zenodo.24769058}},
  year         = {2026},
  note         = {Version of 4 December 2026; produced by AI systems, not checked by a person, as the preprint
                  states},
}
@misc{johnson-p2b,
  author       = {Johnson, Addison J.},
  title        = {Two-layer signed difference sets from {P}aley schemes and pencil transversals},
  howpublished = {Zenodo preprint, \url{https://doi.org/10.5281/zenodo.24768978}},
  year         = {2026},
  note         = {Version of 4 December 2026; produced by AI systems, not checked by a person, as the preprint
                  states},
}
@misc{johnson-135,
  author       = {Johnson, Addison J.},
  title        = {Signed difference sets with $k-\lambda = 36$ in the non-cyclic abelian groups of order 135},
  howpublished = {Zenodo preprint, \url{https://doi.org/10.5281/zenodo.24768831}},
  year         = {2026},
  note         = {Version of 4 December 2026; produced by AI systems, not checked by a person, as the preprint
                  states},
}
@misc{johnson-method,
  author       = {Johnson, Addison J.},
  title        = {Evidence and provenance for a signed difference set dataset based on {G}ordon's table},
  howpublished = {Zenodo preprint, \url{https://doi.org/10.5281/zenodo.24769116}},
  year         = {2026},
  note         = {Version of 4 December 2026; describes version 1.1 of~\cite{johnson-sds}; produced by AI systems,
                  as the preprint states},
}
```

`johnson-sds` may add to its note: "version 1.2, 4 December 2026 (89 further exclusions)", once its DOI is read
from the record (not in the files on hand).
