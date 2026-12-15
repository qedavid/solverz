# Section 2 (preliminaries) rewrite: notes (2026-11-28)

Decisions 5c, 7c, 18a, 25ab, 26; findings F3, F4. Only `sections/preliminaries.tex` edited. `python appendix.py`
(64 statements; as stated 24, special form 35, checker 5; appendix.tex unchanged) and `latexmk` pass: no undefined
references or citations, the same 6 overfull boxes as before (tables/appendix, none in section 2), no new warnings.

## Per statement

Every label and `% C..` comment kept; split statements keep the label on the Lean form. Lean names below are the
lemmas each printed form was written from (signatures read in `lean/SignedDifferenceSets/`).

| Label | Change |
|---|---|
| lem:square, lem:translate, lem:contraction | unchanged (map renamed π) |
| thm:turyn | Lean form (`IsSDS.contract_congr_pow`): first congruence, H ≠ 0. The second congruence is a one-line consequence after it (sum over h′). |
| thm:ma | Lean form on Z_{p^j} × K: a(h+u) ≡ a(h) mod p^b under hypothesis (C) (= `CycloFacts p p^{j-1}`, true for all p, j; Lean checks it per pair), plus p^b ≤ 2c if n ≠ 0 (`MaRule`) and p ∣ λc if b ≥ 1, H ≠ Z_p (`IsSDS.dvd_lam_mul_of_ma`). The congruence is `Ma.dvd_contract_sub` (MaDescent.lean, C26). New rem:ma-general: Ma's p^b X1 + P X2 form. Layered paragraph kept. |
| rem:ma-cyclic | new (F4, a12 draft): (9,8,−1) on Z_3², `\lean{Tests.sds981}\todo{named theorem}`, count as `\todo{macro from numbers.py}`, cites ma-schmidt (DCC Lemma 3.2), schmidt-jaco, layered form ma-schmidt-jcta. Non-congruence on all 12 cosets rechecked by hand. |
| thm:modq | as stated; field renamed 𝔽 (K is a group in thm:ma) |
| thm:selfconjvalue | Lean form (`ImageSearch.exists_tv_eq`): per surjection ψ: Q → Z_d, primes of m self-conjugate mod d, one ε and one i for all characters ζ^ψ of order d; Lean's class-vector identity stated as equivalent. rem:selfconjvalue: published all-χ form. |
| thm:descent | Lean form (`IsSDS.hasSDS_divided`): m = q^j, q self-conjugate on H, m ∣ s − |H|b, box condition over candidate values, conclusion HasSDS (|H|, n1+λ′, λ′) with m²λ′ = λc + |H|b² − 2bs. rem:descent: McFarland's form for any m. |
| thm:mcfarland | Lean form (C9 `IsSDS.exists_translate_fixed'`): SDS, n ≠ 0, gcd(v,n)=1, one translate fixed by all such t. rem:mcfarland: Z[G] form, the common translate (Lander 5.10). Contracted-multiplier paragraph rewritten as prose (C10, C16). |
| thm:exempt | Lean form (C25 `IsSDS.exists_translate_fixed_contract_selfConj`): extra parity condition at self-conjugate primes. rem:exempt: published form; parity automatic for H ≠ 0. |
| thm:partial | Lean form (`MF.exists_multiplier_of_partial`): integer a, conditions (1) c²|H| − 2cs + μ < n1(L+1), (2) point-mass condition; conclusion a(x) = a(tx − g) (a multiplier, not a fixed translate: scope.tsv's text "translate fixed by t" is inaccurate). rem:partial: S form. |
| thm:fbound | as stated; Z_m → Z_u, φ → ϕ (totient), e → f |
| thm:kronecker | as stated; e → f |
| thm:leungschmidt | Lean form = the two consequences (`InertiaDescent.false_of_inertia`, `Confinement.mul_le_of_confined`), header "after Leung and Schmidt"; says both are ours and proved in §3. rem:leungschmidt: Thms A, B and the old "we use it twice" paragraph. See Unclear 1. |
| thm:ils | Lean form (`TomographyFlat.sum_contract_flat`): incidence identity with the incidence count as hypothesis. rem:ils: Z_p^r specialization = ILS formula. |
| thm:tan | Lean form (`IsSDS.exists_channel_twist`, `IsSDS.exists_channel_shift`): a(Tx) = εa(x − x0) + C(x), C of period u/p, on Z_u, u = p^{b+1}w. rem:tan: channel form, and why periodicity = the channel statement. |
| thm:arasuma | Lean form (`ArasuMa.exists_x0_of_a1Base`) specialized to λ = 0, A1Base translated into hypotheses (n/p ≡ 3 mod 4, t ≡ 1 mod w primitive mod p, the 4-torsion condition on Z_w). rem:arasuma: published structure. See Unclear 2. |
| thm:wilbrink | unchanged |
| thm:pds | part 1 only (`IsPDS.isSDS_minusZero`); PDS parameters (v, k_P, λ_P, μ_P), definition added. Part 2 → rem:pds (not in Lean). |
| rem:carryover | new subsection sec:carryover (F3, 25a): what uses only DD^(−1) = n + λG carries over; the box [−c,c] costs a factor 2; what needs D ≥ 0 (Hall, second multiplier, Miller, last step of the partial theorem, non-cyclic Ma forms); recovered via G ∓ D at μ′ = v ∓ 2s + λ; refs eq:complement, lem:pointmass, thm:defectmult, thm:ramified, thm:complement. |
| intro paragraph | rewritten: statements printed as Lean proves them, published forms as remarks; the "comments % Cn" sentence removed (7c). No internal IDs remain in section 2's text. |

## Data files not changed (for the caller)

After this rewrite the printed statements are the Lean forms, so `data/scope.tsv`'s difference texts for the old
special-form rows are stale. Proposed, if the column keeps meaning "cited Lean vs printed statement":

- `scope.tsv` verdict → `as stated` for turyn, ma, selfconjvalue, descent, mcfarland, exempt, partial, leungschmidt,
  ils, tan, arasuma, pds, with the difference column describing printed vs published instead.
- `appendix.py` CLOSER additions: `thm:ma` → `Ma.dvd_contract_sub`; `thm:tan` → `IsSDS.exists_channel_twist`,
  `IsSDS.exists_channel_shift`; `thm:descent` → `IsSDS.hasSDS_divided`; `thm:exempt` →
  `IsSDS.exists_translate_fixed_contract_selfConj`; `thm:mcfarland` → `IsSDS.exists_translate_fixed'`;
  `thm:arasuma` already cites `ArasuMa.exists_x0_of_a1Base`; `thm:ils` could drop `Tomography.sum_contract_lines` to second place.
- Option: the integer-vector form of McFarland is in Lean (`exists_translate_fixed_of_autocorr'`, MultiplierWitt.lean;
  self-conjugate version `exists_translate_fixed_of_autocorr_selfConj`). Citing it would let thm:mcfarland print the full
  Z[G] form (published form plus the common translate).
- Whether decision 26's appendix column should instead record "Lean vs published" is for the caller (see Unclear 3).

## List 5: quoted results used once (25b), for the section 3 rewrite

Not moved. "Uses" = uses outside the appendix in sections/*.tex and drafts/*.tex.

| Result | Where it is used | Suggestion |
|---|---|---|
| thm:leungschmidt + rem:leungschmidt | only sec:res-descent (results.tex 632, 655; intchannel and inertia text) | move to sec:res-descent; merge with thm:confinement / thm:inertia (see Unclear 1) |
| thm:arasuma + rem:arasuma | nowhere (appendix only); duplicates thm:signedam | fold into thm:signedam as its λ = 0 case and attribution; needs the label dropped from scope.tsv |
| thm:tan + rem:tan | thm:dichotomy (results 830), implicitly signedam and intchannel proofs; method, tables | move to sec:res-channels |
| thm:ils + rem:ils | sec:res-lines only (results 729, 802, 854); method, tables, drafts/open 141 | move to sec:res-lines |
| thm:kronecker | thm:inertia proof (687), cor:ruleW text (953); method, tables | stays (two subsections) or to sec:res-descent |
| thm:fbound | thm:unram comparison (628); reach, tables, method | used as a criterion directly; stays |
| lem:square | thm:twotorsion (86) | basic; stays |
| thm:selfconjvalue, thm:descent, thm:exempt, thm:partial, thm:modq, thm:wilbrink | no §3 proof uses them; applied directly as criteria (tables, method, reach, drafts/open) | stay, unless §3 gets a home per criterion |
| Miller paragraph (C92) | thm:ramified only | move next to thm:ramified (its header already credits Miller) |
| halving split paragraph (C26, C37, C74) | thm:halving only | move next to thm:halving (its header repeats the credit) |
| Baumert paragraph (C52) | method section | move to the method section |
| orbit-counting paragraph (C66, C67) | results "Orbits and fibres of a multiplier" | move there |

## List 6: notation (referee: F, m, c, μ, v)

Fixed inside section 2: μ is always the constant term of an autocorrelation n[g=0] + μ (λ for D, λc for a
contraction, v ∓ 2s + λ for G ∓ D), defined once in sec:basics; PDS parameters (v, k_P, λ_P, μ_P); m only as the root in
n = m²n1 (partial now n = n1 n2); cyclic orders u (fbound, LS, Tan) instead of m; F only as Schmidt's F / the chain end
(field is 𝔽, Tan's contraction is a); c only the fibre size; v only |G|; π for homomorphisms, ϕ (`\phi`) for Euler's
function; LS generator x0 (a is the contraction); ILS Q0 instead of K; exponents in congruences f instead of e.

Needed elsewhere:
- results.tex 50 and lem:pointmass / thm:defectmult: m = (k − s)/2 (minus points) and n = n1 m; suggest N for the minus
  count and n = n1 n2.
- results.tex thm:unram, confinement, intchannel, inertia, signedam: modulus m → u (matches section 2); thm:unram writes
  φ(m) → ϕ(u).
- m as sqrt(n/p) and |V| (cube, lineblocks): other letters.
- F: fixed subgroup (563, 591), contraction (thm:dichotomy), group G = F × Z_r (thm:periodpair): rename (e.g. Fix(t), a, E).
- c as elements of V (thm:lineblocks): rename.
- μ = v − 2s + λ (thm:complement) fits the new convention as μ′ with the sign; PDS μ in thm:pdsconverse → μ_P; λ′ − μ in
  constructions.tex 9 and drafts/constructions.tex 21 → λ_P − μ_P.
- v = D1 − D2 (thm:periodpair, 591): rename.
- φ for homomorphisms in results (e.g. 266 φ_W) vs π in section 2: harmonize.

## References that now point elsewhere (other sections)

- results.tex 116: "Theorem~\ref{thm:pds}(2)" → part 2 is now Remark~\ref{rem:pds}.
- constructions.tex 9, drafts/constructions.tex 12 and 21: "Theorem~\ref{thm:pds}(1)" → "Theorem~\ref{thm:pds}".
- results.tex 632, 655: "use Theorem~\ref{thm:leungschmidt}", "part 1 of Theorem~\ref{thm:leungschmidt}" → Remark~\ref{rem:leungschmidt} (part 1).
- results.tex 708: "(R102)" internal ID (7c).
- thm:signedam proof: "Tan's theorem at prime-power order" without a reference → Theorem~\ref{thm:tan}.

## Unclear

1. thm:leungschmidt: Lean proves none of Leung–Schmidt's theorems; its Lean form is our two consequences, which are
   Theorem inertia and (the core of) Theorem confinement in §3. Printing them in §2 duplicates §3 and puts our results in
   the known-results section (the header says "after Leung and Schmidt" and the text says they are ours). Cleaner: make
   Leung–Schmidt a remark in sec:res-descent and drop `thm:leungschmidt` from scope.tsv (appendix.py asserts that every
   scope.tsv label is a numbered statement, so this needs the data change).
2. thm:arasuma: same duplication with thm:signedam (printed at λ = 0). The A1Base hypotheses were translated by hand
   (GenV/GenP/TwistsSeen/A1Arith ⇔ the printed conditions); the refuter's D1 pass should check this, and likewise the
   translations of (C) ⇔ CycloFacts, the class-vector form in thm:selfconjvalue, the T-conditions in thm:leungschmidt(2)
   (⇔ t ≡ 1 mod u/p, t ≢ 1 mod u) and the incidence form in thm:ils.
3. The meaning of the appendix's scope column after decision 26 (cited Lean vs printed, or Lean vs published).
4. rem:ma-general says the coset sums satisfy Ma's hypothesis by Turyn's argument, and rem:exempt says parity is
   automatic for H ≠ 0: both standard, neither in Lean, neither reviewed.
5. The layered-form sentence after thm:ma ("divides the contraction to H/P by p^b") was kept verbatim; worth a look in D1.
