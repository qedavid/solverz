# Credit-gap check for P2: C9, C15, C16; C24, C32, C35, C53, C77; C1–C4; sets Z3–Z7, Z12–Z14 (2026-11-26)

Refuter, literature task. Paths: `WT/` = `.worktrees/signed-difference-sets/problems/signed-difference-sets/`; `LIB/` =
`problems/signed-difference-sets/scratch/library/` (main folder; `text/papers/L<n>.txt` and `text/books/*.txt` are text
extractions of the PDFs, ids from `LIB/index.md`). "Opened" = read in the full text (library text or web page); "snippet" = search
result only. Verdict scale as in `WT/reviews/R96/summary.md`: KNOWN / SDS FORM OF KNOWN / PARTLY KNOWN / NOT FOUND / CREDIT WRONG;
sets: KNOWN SET / KNOWN METHOD / NOT FOUND.

## Summary table

| Item | Verdict | Suggested credit line (condensed; full line in the item's section) |
|---|---|---|
| C9 | SDS FORM OF KNOWN (multiplier part KNOWN as stated) | McFarland 1970 thesis Thm 9.1 = Tan 2018 Result 3.2 = Gordon 2023 Thm 5.1 (already for D ∈ Z[G]); the common translate for all of M: Lander 1983 Thm 5.10 (DS, gcd(v,k)=1; cf. McFarland–Rice 1978, Lander Thm 5.7). Lean: ours. |
| C15 | SDS FORM OF KNOWN | The squarefree case of Gordon Thm 5.1; elementary proof = Hall's Frobenius step (Lander Thm 5.3) + McFarland's EE^(−1)=1 step (Tan Lemma 3.3). Lean: ours. |
| C16 | SDS FORM OF KNOWN | Gordon Thm 5.1 / Tan Result 3.2 applied to the contraction; Lander 1983 Thm 5.6 (Contracted Multiplier Thm, DS); AGZ 2021 Thm 4.1, §4 (CW); Gordon 2023 §5 uses it. Exhaustion certificate, Lean: ours. |
| C24 | CREDIT WRONG (fact folklore) | Lander Thm 2.12 is the self-dual extended-code theorem (p ∥ n, p ∤ λ), not this; MacWilliams–Mann compute p-ranks of Paley/Singer sets. Cite as standard (ring map Z[G] → K), cf. Lander 1983 §4.2, Pott 1995 Prop 1.2.16. |
| C32 | SDS FORM OF KNOWN (credit correct) | Schmidt LNM 1797 Thm 2.2.8 (its proof, one step) + F-bound Thm 2.3.2 (signed form Tan Result 2.12); C32's bound = Tan 2.12 at F = m/p. |
| C35 | SDS FORM OF KNOWN (credit correct) | As C32 along a chain; Schmidt Remark 2.2.6 for p = 2 (8 \| d). |
| C53 | SDS FORM OF KNOWN (credit correct) | Tan 2018 Thm 3.4 on Tan's κ (proof of Thm 4.10); for u = 2 McFarland (Gordon Thm 5.1). General (ψ, ε), coset search: ours. |
| C77 | KNOWN multiplier step (credit correct); parts ours | Tan Thm 3.4 with Lemma 3.3 (Kronecker); cf. Cor 3.5–3.6. Hypothesis in proof-internal form, unit-1 normal form with periodic term, ShiftProfile: ours. |
| C1 | KNOWN | Gordon 2023 Lemma 1.1. |
| C2 | KNOWN (folklore) | Implicit in Gordon 2023 (Lemma 1.1, Thm 5.1) and He–Wu 2026 §4; DS translates (Lander ch. 4). |
| C3 | KNOWN | He–Wu 2026 Lemma 4.1 (4.2)–(4.3); Gordon 2023 Lemma 5.2 (citing BJL Lemma VI.5.4, AGZ Lemma 2.5). |
| C4 | KNOWN | He–Wu 2026 Lemma 4.1 (4.1) with Σ K_x = k. |
| Z3 (25,12,1) C5² | NOT FOUND (set); KNOWN METHOD in kind | Exhaustive search; a signed union of order-8 cyclotomic classes of GF(25) (cf. Gordon §3, HCG §5). Gordon lists the row "All, Noncyclic exhaust" since 2026-11-12. |
| Z4 (27,10,1) C3³ | KNOWN METHOD | He–Chen–Ge 2024 Thm 4.1 at m = 1 (stated for m even; verified equivalent to O7; the construction also works for odd m with D′ the quadratic character, checked m = 3). Not a new construction. |
| Z5 (27,10,1) C3×C9 | NOT FOUND | Exhaustive search; not HCG-shaped. Upstream Yes since 2026-11-12. |
| Z6 (27,14,5) C3×C9 | NOT FOUND | Parameters of Gordon Prop 2.3, but no (27,13,6) DS exists in C3×C9 (Gordon's DS table), and O10 is not P − {0} of a skew set. Upstream Yes since 2026-11-12. |
| Z7 (361,316,141) C19² | NOT FOUND (set); KNOWN METHOD in kind | Octic cyclotomy of GF(361) (index-2 case), as recorded (R3). Still Open upstream. |
| Z12 (10 rows) | NOT FOUND in print; KNOWN METHOD for N130/132/137/139 (RDS, ours per R96) and N170 (He–Wu Thm 5.3 step on L₂(6)) | All ten "Noncyclic exhaust" upstream since 2026-11-12 (after our email). |
| Z13 (3 rows) | NOT FOUND | Prescribed-automorphism orbit search (gcd(v,n) = 9, no Thm 5.1 multiplier) and order-16 cyclotomy of GF(49). Still Open upstream. |
| Z14 (7 rows) | KNOWN METHOD; parameters known on other groups | He–Wu Thm 5.3's P − {0} step, Example 5.4 gives (64,22,6), (256,106,42) on C2⁶, C2⁸; our groups differ; PDS per R9 (3-PCP, Malandro–Smith, hyperoval, GF(256) classes). Still Open upstream. |

**Most important for the paper:** (1) C24's "Lander Thm 2.12" is a different theorem; (2) C9/C15/C16 can be credited in one
line to McFarland via Gordon 2023 Thm 5.1, which is already stated for integer group-ring elements, plus Lander Thm 5.10 and
5.6; (3) Z4 is He–Chen–Ge's construction (and their m-even restriction is removable); (4) Gordon's table now lists Z3–Z6 and
all of Z12 as found by his own exhaust, dated three days after our email.

**Verdict: FLAWED (credit records).** One recorded credit is wrong (C24). Three claims had no credit line (C9, C15, C16); they
are the SDS form of McFarland's theorem, already stated for Z[G] in Gordon 2023 Thm 5.1. Z4 is a printed construction used
outside its stated range. No mathematical statement was broken.

## Item 1. C9, C15, C16 (multiplier theorem, fixed translate, contraction)

**Sources opened (full text, library).**
- Gordon 2023 (`LIB/text/papers/L1.txt`, arXiv:2212.10630 = DCC 91 (2023)), §5, Thm 5.1, verbatim in substance: G abelian of order
  v, exponent e; **D ∈ Z[G]** with DD^(−1) ≡ n mod G, gcd(v, n) = 1, n = Π p_i^{e_i}; t with gcd(v, t) = 1 and t ≡ p_1^{f_1} ≡ … ≡
  p_s^{f_s} mod e. "Then t is a multiplier of D, and some translate of D is fixed by t." Gordon: "The following theorem is in
  McFarland's thesis (see Result 3.2 in [12])", [12] = Tan, DCC 86 (2018). Then Lemma 5.2 (intersection numbers on a subgroup H:
  Σ b_h = s, Σ b_h² = k + λ(d − 1)) and, citing AGZ Algorithm 1, the array whose "columns are orbits of the multiplier group in H,
  the rows are orbits of the multiplier group in G/H".
- Tan 2018 (`L4.txt`, arXiv:1610.01914v4), Result 3.2 (McFarland, "[30, Thm. 9.1]" = McFarland's 1970 Ohio State thesis): the
  same statement for D ∈ Z[G], ending "D has a translate D′ = Dg such that D′^(t) = D′". Lemma 3.3 and Thm 3.4 (generalized
  multiplier theorem over Z[ζ_u][G], gcd(n, |G|) = 1, t fixing all prime ideals over n in Z[ζ_v]), Cor 3.5 (translate fixed
  by one multiplier when gcd(t − 1, ·) = 1).
- Lander 1983 (`LIB/text/books/Lander_1983_…txt`), ch. 5: Thm 5.3 (First Multiplier Thm, p > λ), Thm 5.4 (Second Multiplier Thm,
  n₁ > λ, t ≡ p_i^j mod exp G), **Thm 5.6 (Contracted Multiplier Theorem**: t ≡ p_i^j mod exp(G/H), n₁ > hλ or n₁ = n ⇒ t is a
  G/H-multiplier), Thm 5.7 (numerical multipliers fix a translate; notes §5.3: "McFarland and Rice [99] proved Theorems 5.7 and
  5.9"), **Thm 5.10**: "(v,k) = 1. Then any group of multipliers fixes an equal number of points and blocks. In particular, some
  translate of D is fixed by all multipliers", proof by the product of the elements of gD, f(g) = g^k f(1), which is the
  centroid argument of C9 with k in place of s.
- Arasu–Gordon–Zhang 2021 (`L14.txt`, arXiv:1908.08447): Thm 4.1 (McFarland, for an ICW_d(m, k), gcd(m, k) = 1, t ≡ p_i^{f_i}
  mod m ⇒ t a multiplier), applied to the folded A^(d) ("d-multiplier"); §3 "P and N must each be the union of orbits of the
  multiplier group. This applies to the folded versions in Z_d and Z_m as well".

**C9 (multiplier theorem with one translate fixed by all of M): SDS FORM OF KNOWN; the multiplier part is KNOWN as stated.**
Gordon Thm 5.1 is already stated for D ∈ Z[G], so it applies to an SDS verbatim; it is McFarland's (thesis 1970, Thm 9.1, via
Tan Result 3.2). What Gordon/Tan state is a translate fixed by *one* t. The simultaneous translate (one translate fixed by every t
in M, via Σ D(x)·x and gcd(s, v) = 1) is the integer-vector form of Lander Thm 5.10 (DS, gcd(v, k) = 1); McFarland–Rice 1978
(Lander Thm 5.7) gives it for DS without the gcd condition. Recorded credit in `WT/claims/C9.md` (Gordon Thm 5.1, McFarland,
Tan Result 3.2) is correct but incomplete: add Lander Thm 5.10 for the common translate. Ours: Lean (Witt-vector proof for every
n prime to v). Check of the step: gcd(s, v) = 1 follows from s² = n + λv and gcd(n, v) = 1 (a prime dividing s and v divides n),
so the hypothesis is automatic; centroid of D(· + a) is c − s·a, so a exists uniquely; a multiplier image D'^(t) = D'(· − g) has
centroid t·0 = 0 = s·g ⇒ g = 0. Sound.

Suggested credit: "McFarland's multiplier theorem (thesis 1970, Thm 9.1; stated for D ∈ Z[G] as Tan 2018 Result 3.2 and for SDS in
Gordon 2023 Thm 5.1); the common translate by the centroid as in Lander 1983 Thm 5.10 (cf. McFarland–Rice 1978). Lean proof: ours."

**C15 (squarefree n): SDS FORM OF KNOWN (special case of C9's sources).** With e_i = 1 it is Gordon Thm 5.1 / Tan Result 3.2
exactly (t ≡ p^f on G for each p | n is "t ≡ p_i^{f_i} mod e"). The elementary proof recorded (Frobenius D^(p) ≡ D^p mod p, CRT
over the primes of n, then W' = nE with EE^(−1) = 1 ⇒ E = ±g) is Hall 1947's Frobenius step (Lander Thm 5.3; Lander's notes §5.2 credit Hall for cyclic groups,
then extended to abelian groups) finished by McFarland's unit-element step (Tan Lemma 3.3 is its Z[ζ_u] form); it needs no p > λ because the coefficient
argument replaces positivity. Checked: D^(t)D^(−1) ≡ D^{p^f−1}(n + λG) ≡ λ s^{p^f−1} G ≡ λG mod p (if p | λ both sides vanish; if
p ∤ λ then p ∤ s since s² ≡ λv, gcd(p, v) = 1, and s^{p^f−1} ≡ 1). Recorded credit in `C15.md`: none; ledger Z15 "McFarland's
multiplier theorem" is right.

Suggested credit: "the case n squarefree of McFarland's theorem (Gordon 2023 Thm 5.1); the elementary proof is Hall's Frobenius
argument (Hall 1947; Lander 1983 Thm 5.3) with McFarland's E E^(−1) = 1 step (Tan 2018 Lemma 3.3). Lean: ours."

**C16 (multiplier-fixed coset sums on a quotient): SDS FORM OF KNOWN.** Gordon Thm 5.1 is stated for any D ∈ Z[G] with
DD^(−1) ≡ n mod G, so it applies verbatim to the contraction a ∈ Z[H] (aa^(−1) = n + λ(v/|H|)·H, gcd(|H|, n) = 1), with t
needed only mod exp(H). In print: DS form Lander 1983 Thm 5.6 (Contracted Multiplier Theorem); λ = 0 form AGZ 2021 Thm 4.1 applied
to the folded A^(d) ("d-multiplier", §4) and §3 (orbits on the folded versions); Gordon 2023 §5 uses the multiplier orbits "in H"
and "in G/H" in his search. The integer-vector statement (any a with aa^(−1) = n + μH) is Tan Result 3.2 itself. The kernel
exhaustion as a certificate and the Lean: ours (as R96 already recorded for C10).

Suggested credit: "McFarland's theorem (Gordon 2023 Thm 5.1, Tan 2018 Result 3.2) applied to the contraction, as in Lander 1983
Thm 5.6 (DS) and Arasu–Gordon–Zhang 2021 Thm 4.1, §4 (CW); Gordon 2023 §5 searches with it. Exhaustion certificate, Lean: ours."

## Item 2. Recorded sources: C24, C32, C35, C53, C77

**C24 (mod-q vanishing ψ(D)ψ(D^(−1)) = 0): CREDIT WRONG (numbers point to other statements); the fact itself is folklore.**
- Lander 1983 Thm 2.12 (opened, `LIB/text/books/Lander_1983_…txt`, p. 57): "Let D be a symmetric (v,k,λ) design. Suppose p is a
  prime such that p ∥ n and p ∤ λ. Then the extended F_p-code of D has dimension ½(v+1) and is self-dual …"; the proof is by
  invariant factors of the incidence matrix. No group, no characters: it is not C24. Lander's notes §2.3 call Thm 2.12 a folk
  theorem (Gleason), first in print in MacWilliams–Sloane–Thompson 1973, and list MacWilliams–Mann [86] only among those who
  computed the code dimensions of PG(m, q).
- MacWilliams–Mann 1968 (Inform. Control 12, 474–488; not opened, the DTIC copy returned 403): by Moore–Pollatsek 2013 Thm 13.2
  and Ding 2014 §6 (both opened in `LIB/text/books/`) and Pott 1995 Cor 3.2.9 (opened), the paper computes the p-ranks of the
  Paley and Singer difference sets. It is the classical *application* of characters to p-ranks, not a statement of C24.
- The mechanism is in print in two textbook forms: Pott 1995 Prop 1.2.16 (opened: the K-rank of a group-invariant matrix is the
  number of characters χ with χ(A) ≠ 0, char K ∤ |G|) and Lander 1983 ch. 4 §4.2 (Prop 4.7–4.8, proof of Thm 4.10: a reversible
  self-orthogonal G-code is 0; the F_r-code's dimension is the number of characters "involved"). C24 itself is the one-line
  ring-homomorphism argument and needs no hypothesis on char K versus |G|.
Suggested credit: "standard (a ring homomorphism ℤ[G] → K applied to DD^(−1) = n + λG); it is the principle behind the character
description of F_p-codes of difference sets (Lander 1983 §4.2; Pott 1995 Prop 1.2.16) used by MacWilliams–Mann 1968 for p-ranks.
SDS statement and Lean: ours." Drop "Lander Thm 2.12" (it is the code self-duality theorem for symmetric designs).

**C32 and C35 (field descent, one step and chains): SDS FORM OF KNOWN; recorded credit correct, add the F-bound's number.**
- Schmidt 2002, LNM 1797 (opened, `LIB/text/books/Schmidt_2002_…txt`): Def 2.2.5 (F(m, n)), **Thm 2.2.8** verbatim: "Assume
  XX̄ = n for X ∈ Z[ξ_m] … Then Xξ_m^j ∈ Z[ξ_{F(m,n)}] for some j"; the proof picks s ≡ 1 mod p_i^{b_i}, σ_s fixes all primes
  over every q | n, so X^σ = ηX: exactly C32's step. **Thm 2.3.2 (F-bound)**: X = Σ a_i ξ^i with 0 ≤ a_i ≤ C ⇒ n ≤
  C²F(m,n)²/(4φ(F(m,n))). Remark 2.2.6: b_i ≥ 2 when p_i = 2 (C35's "8 | d for p = 2").
- Tan 2018 (opened, `L4.txt`): Def 2.10 (F(v, n), the refined Leung–Schmidt form), Result 2.11 = Schmidt Thm 2.2.8 ("proved in
  [34, Thm. 2.2.8]"), Result 2.12 (F-bound for |a_i| ≤ C: n ≤ C²F²/φ(F), no factor 4).
- Check: C32's bound φ(m)·n ≤ m·(m/p)·c² with p² | m is Tan's Result 2.12 at F = m/p, C = c, since φ(m) = p·φ(m/p) when p | m/p:
  m·F·c²/φ(m) = c²F²/φ(F). C32/C35 use a descent target F they verify (decomposition-group test "t ≡ q^e mod the q-free part of
  m"), not the minimal F(m, n); Schmidt's proof works for any such target, so this is the proof of Thm 2.2.8, not its statement.
Suggested credit (both): "Schmidt's field descent (LNM 1797, Thm 2.2.8 and its proof, along a chain for C35) with the F-bound
(Thm 2.3.2; signed form Tan 2018 Result 2.12) on the contraction of an SDS; the decomposition-group test per step, Lean, rows: ours."

**C53 (order-2 channels): SDS FORM OF KNOWN; recorded credit correct.** Tan 2018 Thm 3.4 (opened; quoted in item 1) and its use
in Thm 4.10's proof: "G = U × V … χ a character of U of order u … κ : Z[G] → Z[ζ_u][V], κ(h) = χ(h) (h ∈ U), κ(g) = g (g ∈ V);
X = κ(E) … XX̄ = k². By Theorem 3.4 and Corollary 3.6, we have X^t = X". That κ is C53's channel. For u = 2, Z[ζ₂] = Z, so the
multiplier step is McFarland's theorem (Gordon Thm 5.1, λ = 0) on X ∈ Z[H], as `C53.md` already says. C53's channel over any ψ
with ε nontrivial on ker ψ (no direct-product splitting G = U × V) is a mild generalisation, checked: for a character τ of H,
τ(X) = (τ∘ψ · (−1)^ε)(D) and that character of G is nontrivial, so |τ(X)|² = n. Ours: the general twist, the coset search on
the channel, Lean, rows.
Suggested credit: "Tan 2018 Thm 3.4 (for u = 2: McFarland, Gordon 2023 Thm 5.1) on Tan's twisted contraction κ (proof of
Thm 4.10); general (ψ, ε), coset search, Lean: ours."

**C77 (channel multiplier at prime order p): KNOWN for the multiplier step; recorded credit correct; one part not in Tan.**
Tan Thm 3.4 (X ∈ Z[ζ_u][G], XX^(−1) = n, gcd(n, |G|) = 1, σ_t fixing every prime over n in Z[ζ_v] ⇒ X^(t) = ±ζ_u^e g X); its
proof's last step is Lemma 3.3 (XX^(−1) = 1 ⇒ X = ±ζ_u^e g, via Kronecker, Result 2.3), so "Lemma 3.3 the Kronecker step" is right.
C77 takes u = p, group Z_w, gcd(n, w) = 1 (p | n allowed, as in Tan). Two parts are not Tan's statement: (i) C77's hypothesis is
the intermediate congruence of Tan's proof (χ(F^(T))·conj χ(F) = nη, η integral) rather than the prime-ideal condition; (ii) the
unit is normalised to 1 with a w-periodic correction C. Tan's nearest result is Cor 3.6 (t ≡ 1 mod u, V a p-group, XX̄ = k², k
prime to p ⇒ a translate with X^(t) = X), whose hypotheses differ. Suggested credit: "Tan 2018 Thm 3.4 with Lemma 3.3 (cf. Cor
3.5–3.6 for the normalisation); the channel form on Z_p × Z_w, the unit-1 normal form with the periodic term, ShiftProfile, Lean:
ours." (I did not re-derive (ii); it is Lean-checked per `WT/claims/C77.md`.)

## Item 3. C1–C4 (basic facts): one line each

Opened: Gordon 2023 (`L1.txt`) §1 and §5; He–Wu 2026, arXiv:2608.22936 (`L3.txt`) §4.1; Lander 1983 ch. 4–5.

| Claim | Verdict | Standard reference (suggested credit line) |
|---|---|---|
| C1 square condition (Σ D)² = k + λ(v − 1) | KNOWN | Gordon 2023 Lemma 1.1 ("s = √(λ(v−1)+k) must be an integer, \|P\| = (k+s)/2, \|N\| = (k−s)/2"); for CW the classical k = s², for DS λ(v−1) = k(k−1). Lean: ours. |
| C2 translation and negation | KNOWN (folklore) | Not stated as a lemma for SDS; used in Gordon 2023 Lemma 1.1 ("without loss" sign choice, s > 0) and Thm 5.1 (translates), He–Wu 2026 §4 ("After translating D, if necessary … the translate aD satisfies"); for DS: every translate of a difference set is one (Lander 1983 ch. 4). Lean: ours. |
| C3 contraction: Σ_h a(h)a(h+g′) = λ\|φ⁻¹(g′)\|, \|a(h)\| ≤ \|φ⁻¹(h)\| | KNOWN | He–Wu 2026 Lemma 4.1, eqs. (4.1)–(4.3) (Σ A_x² = n + λh, Σ A_x A_{x−y} = λh, \|A_x\| ≤ K_x ≤ h), and Gordon 2023 Lemma 5.2 (eqs. (7)–(8)), which cites BJL Lemma VI.5.4 and AGZ 2021 Lemma 2.5 for the intersection numbers (BJL not opened). For a non-surjective φ C3's \|φ⁻¹(g′)\| form is the same identity on the image. Lean: ours. |
| C4 Σ\|a(h)\| ≤ k and k − Σ\|a(h)\| even | KNOWN | He–Wu 2026 Lemma 4.1 (4.1): \|A_x\| ≤ K_x, K_x ≡ A_x (mod 2), with Σ K_x = k stated just before it; C4 is the sum of these. He–Wu (arXiv 2026-08) predates C4. Lean: ours. |

## Item 4. The early sets: Z3–Z7, Z12, Z13, Z14

**Sources.** Opened: Gordon 2023 (`L1.txt`: Props 2.1–2.3, Thm 3.2, Thm 4.1, §5–6), He–Chen–Ge 2024 (`L2.txt`: Lemma 3.1, Thm 3.7,
Thm 4.1, §5), He–Wu 2026 (`L3.txt`: Thm 5.3, Example 5.4, Thm 5.6); Gordon's dataset at e3bf810
(`problems/signed-difference-sets/scratch/data/gordon/sds.json`) and at **0363d5b** (`scratch/crosstables/data/signed-difference-sets/sds.json`,
"Add files via upload", the 2026-11-12 update); Gordon's DS table (`scratch/crosstables/data/difference-sets/ds.json`); earlier
reviews `WT/reviews/R2.md`, `R3.md`, `R6.md`, `R9.md`. Web searches: "signed difference sets" cyclotomic classes construction
2025/2026 (found only HCG 2306.05631, He–Wu 2608.22936, Feng–Xiang 1101.2994, the Momihara–Wang–Xiang survey 1809.03007);
"signed difference set" noncyclic abelian new existence 2026 (only He–Wu; arXiv:2606.13536, opened, is about skew-Hadamard DS
in non-abelian groups, irrelevant); index-2 Gauss sums order 8 GF(19²) (nothing specific). Scripts: `G/scripts/` (`sds.py`,
`an2.py`, `zeros.py`, `shape.py`, `stab.py`, `hcg.py`, `hcg3.py`).

**Upstream status (computed from the two dataset snapshots).**

| Row | Ours | e3bf810 | 0363d5b (2026-11-12) |
|---|---|---|---|
| N49 (25,12,1) C5² | Z3, 2026-11-05 | Open | All, "Noncyclic exhaust" |
| N61 (27,10,1) C3³ | Z4, 2026-11-05 | Open | Yes, "Noncyclic exhaust" |
| N62 (27,10,1) C3×C9 | Z5, 2026-11-05 | Open | Yes, "Noncyclic exhaust" |
| N68 (27,14,5) C3×C9 | Z6, 2026-11-05 | Open | Yes, "Noncyclic exhaust" |
| N127–N132, N137, N139, N169, N170 | Z12, 2026-11-07 | Open | all 10 Yes, "Noncyclic exhaust" |
| N35840 (Z7); N286, N352, N638 (Z13); all 7 Z14 rows | | Open | still Open |
| N67 (27,14,5) C3³; N73 (27,17,8) C3³ (not Solutions; `WT/corrections.md`) | | Open | Yes ("Noncyclic exhaust"; N73 "Gordon 2023, Theorem 4.1") |

So Gordon's "Noncyclic exhaust" entries for Z3–Z6 and Z12 appeared three days after P1 v1 reached him (2026-11-09); none of
these rows names a printed source. That is a priority question for the user (R96 §5 item 1), not prior art.

**Per Solution.**

- **Z3, N49 (25,12,1) in C5 × C5: NOT FOUND (set); KNOWN METHOD in kind (cyclotomy).** Recomputed: the stabiliser of O6 in
  AGL(2,5) × {±1} has order 3 (`stab.py`), its linear part has characteristic polynomial x² + x + 1, so O6 is (up to an affine
  map) a signed union of four cyclotomic classes of order 8 of GF(25) (3 in P, 1 in N), as R2 found. Signed unions of
  cyclotomic classes are the method of Gordon 2023 §3 (Thm 3.2, quartic residues, prime v) and HCG 2024 §5 (order 4,
  classified); no opened paper uses order 8 or GF(p²). Note 5 has order 2 modulo 8 and −1 ∉ ⟨5⟩: the index-2 Gauss-sum case
  (Feng–Xiang; Feng–Momihara–Xiang build SRGs from such classes; not checked for this set).
  Credit: "found by exhaustive search (E4); it is a signed union of order-8 cyclotomic classes of GF(25), in the spirit of
  Gordon 2023 §3 and He–Chen–Ge 2024 §5."
- **Z4, N61 (27,10,1) in C3³: KNOWN METHOD (the set is He–Chen–Ge's construction outside its stated range).** Rebuilt HCG
  Thm 4.1's D = (x₀,0,G₁) + (0,G₁,x₁) + (0,D′,D′) at m = 1 with D′ = {1} − {2} (Gordon Prop 2.2's (3,2,−1)); it is a (27,10,1)
  SDS and is equivalent to O7 under AGL(3,3) × {±1} (`hcg.py`: canonical forms equal). HCG state m even (Paley PDS in G₁, which
  needs 3^m ≡ 1 mod 4) and never mention v = 27. **New check:** the same construction also works at m = 3 with D′ the
  quadratic character of GF(27) (`hcg3.py`: (2187, 730, 1), |χ(D)|² = 729 for every nontrivial χ), so HCG's "m even" is not
  needed; their family extends to all m ≥ 1 with D′ = the quadratic character (a (3^m, 3^m − 1, −1) SDS for any m, by the Jacobi
  sum). Credit: "He–Chen–Ge 2024 Thm 4.1's product construction at m = 1 (they state m even; it holds for odd m with D′ the
  quadratic character, checked m = 1, 3)". The paper should not present Z4 as a new construction.
- **Z5, N62 (27,10,1) in C3 × C9: NOT FOUND.** HCG's construction needs G₀ × G₁ × G₁ elementary abelian; O8 has no
  HCG-shaped coset profile over any subgroup of order 9 (O7 has (support, sum) per coset (0,0),(3,3),(7,3); O8 has none;
  `shape.py`). R2: trivial stabiliser. Credit: "found by exhaustive search; no known construction".
- **Z6, N68 (27,14,5) in C3 × C9: NOT FOUND (set and parameters on this group).** The parameters are Gordon 2023 Prop 2.3's
  (4n − 1, 2n, n − 2), n = 7, but Prop 2.3 needs a skew Hadamard (27,13,6) DS, and Gordon's DS table has DS(27,13,6,[3,9]) =
  "No (BJL Tables)", so no DS route exists on C3 × C9. O10 with its one negative element translated to 0 has |P′ ∩ −P′| = 8
  (`an2.py`), so it is not P − {0} of a skew set. Credit: "parameters of Gordon 2023 Prop 2.3, on a group where Prop 2.3 cannot
  apply (no (27,13,6) DS in C3 × C9); found by exhaustive search".
- **Z7, N35840 (361,316,141) in C19 × C19: NOT FOUND (set); KNOWN METHOD in kind.** As recorded (R3 F5–F6): a weighted set of
  octic cyclotomic classes of GF(361) (D = C₆ + 2C₇ − G in the group ring). 19 has order 2 modulo 8, −1 ∉ ⟨19⟩ (index-2 case).
  Still Open upstream. Credit as recorded ("ours; nearest work HCG §5, Gordon §3"), adding "the index-2 cyclotomic setting of
  Feng–Xiang" only if someone checks it covers this period identity.
- **Z12 (10 rows, orders 32 and 36): NOT FOUND in print; KNOWN METHOD for four of them, and Gordon's table lists all ten since
  2026-11-12 (after our email).** N130, N132, N137, N139 via a (4,4,4,1) RDS in C4 × C4: the RDS-to-SDS families are ours
  (R96: Z21/Z23 NOT FOUND, RDS themselves Bose 1942 / Pott 1995). N170 (36,11,2) in C6 × C6 = P − {0} for the rook-graph PDS
  L₂(6) = (36,10,4,2), λ − μ = 2: the step inside He–Wu Thm 5.3's proof (R6, R9). Since L₂(n) has λ − μ = n − 4, this works
  only at n = 6. N169 (C3 × C12) is not of this type: its P (one negative at 0) has 2, 3 and 4 differences, not a PDS
  (`zeros.py`). N127–N129, N131, N169: exhaustive search only.
- **Z13: NOT FOUND (sets); method known in kind.** N286 (45,37,1) and N638 (63,47,11): orbit searches under x ↦ 2x. Here
  gcd(v, n) = 9, so Gordon Thm 5.1 gives no multiplier; this is a prescribed-automorphism search (Gordon 2023 §5 searches by
  multiplier orbits). No P, N or zero set is a DS or PDS (`zeros.py`). N352 (49,33,1): order-16 cyclotomic classes of GF(49)
  (signed cyclotomy as in Z3). All three still Open upstream.
- **Z14 (7 rows, P − {0} of a PDS): KNOWN METHOD; parameters known on other groups; sets NOT FOUND.** He–Wu 2026 Example 5.4
  gives SDS(64,22,6) and SDS(256,106,42) on C2⁶ and C2⁸ (Thm 5.3, Desarguesian spread); Z14's N672, N678 (64,22,6) on
  C2² × C4², C8 × C8 and N16957 (256,106,42) on C16 × C16 are the same parameters on other groups, with the PDS from the
  3-subgroup PCP {H×0, 0×H, Δ} (classical) or from Malandro–Smith's L₁₆(7) (R9 F12). N735, N738, N744 (64,46,30) and N17201
  (256,154,90) use NL-type PDS (hyperoval, Malandro–Smith's NL₈(2) complement in C8 × C8, semiprimitive order-5 classes of
  GF(256)). Credit as recorded (He–Wu Thm 5.3's proof step; PDS sources per R9); all 7 rows still Open upstream.

## Literature (opened vs snippet)

Opened (full text in the project library `problems/signed-difference-sets/scratch/library/text/`): Gordon 2023 arXiv:2212.10630
(L1); He–Chen–Ge 2024 arXiv:2306.05631 (L2); He–Wu 2026 arXiv:2608.22936 (L3); Tan 2018 arXiv:1610.01914v4 (L4); Arasu–Gordon–Zhang
2021 arXiv:1908.08447 (L14); Lander 1983, *Symmetric Designs* (ch. 2, 4, 5 and notes); Schmidt 2002, LNM 1797 (§2.2–2.3); Pott 1995
(Prop 1.2.16, Cor 3.2.9); Moore–Pollatsek 2013 (Thm 13.2); Ding 2014 (§6). Web: arXiv:2606.13536 abstract (irrelevant).
Not reached: MacWilliams–Mann 1968 (DTIC copy 403; content known only from the books above); BJL ch. VI (the library copy is a
preview without it); McFarland 1970 thesis (via Tan and Gordon only); McFarland–Rice 1978 (via Lander's notes only); the
Feng–Xiang index-2 papers (search results only: arXiv:1010.4107, 1101.2994, 1201.0701).
Searches that found nothing new: "signed difference sets" cyclotomic classes construction 2025/2026; "signed difference set"
noncyclic abelian groups new existence 2026; index-2 Gauss sums order 8 GF(19²).
