# Report s04: Section 4, Self-conjugacy and character values

File: `sections/new/characters.tex` (`\label{sec:family4}`). Check tool, last run:
`built: build/fix-characters/section.pdf, 13 pages, 4975 words, 0 overfull lines` (no rule hits). Frozen: 5,132 words
plus about 600 moved in. Budget 4,000: **not met, 975 over** (see part 5, point 1). `compare.py`: 21 of 22 statements
present, `rem:ma-noncyclic` missing (by the work order: Example plus one sentence), new labels `res:turyn`,
`res:selfconjvalue`, `res:descent`, `res:ma`.

Structure: 4.1 Turyn's congruence (`sec:turyn`; paragraphs: the interval bound, character values, descent, rigidity
at n = q²) · 4.2 Ma's lemma (`sec:ma`; paragraphs: several self-conjugate primes, the divided contraction, halving,
non-constant cosets and the block structure at n = p^{2a}, non-cyclic Sylow subgroups) · 4.3 Characters of p-group
quotients (`sec:pgroup`; paragraphs: quotients of exponent 2, 3 and 4, Sylow divisibility, the cube rule). One closing
sentence points to Appendix `app:technical`.

Order changed inside 4.2 (same statements): the divided contraction now stands before `prop:maedge` and `cor:mod8`,
which become its two consequences with two-line proofs; the non-cyclic example stands last.

A scratch script (`%TEMP%\s04\numcheck.py`, not in the repo) tested the printed statements on every signed
difference set of the 13 groups of order ≤ 12 it enumerates (Z4, Z6, Z2×Z3, Z8, Z2×Z4, Z2³, Z9, Z3², Z10, Z2×Z5,
Z12, Z4×Z3, Z2×Z6) and all their coordinate quotients: Turyn's congruence (also j = 1 with p | n), interval bound,
descent, rigidity, character values, Ma's congruence and bound, several primes, divided contraction (a), p | λc,
mod 8, the lemma on the variation along P, block structure, halving (a) and (b), small exponents (a)–(c), Sylow
divisibility (a), (b): no failure. This is a check of the converted formulas, not evidence for the theorems.

## 1. Items of `items-s04.md` (123)

- `review-decisions.md:8` St7: applied (`thm:cw195` with proof after `cor:macomb`); the rest concerns §9, §3, §7.
- `review-decisions.md:11` Mt10: applied (`thm:block` and the identity of `rem:defect` in 4.2).
- `review-decisions.md:12` En2: applied for 4.20 (deleted) and B.10 (now a Lemma; no dagger, see part 2); rest n/a.
- `review-decisions.md:13` En3: applied to 4.3/4.4, 4.5/4.6, 4.8/4.9 (and 4.1); the other pairs are §6, §7.
- `review-decisions.md:29` En15: applied (`prop:box` is "Lemma (interval bound)"); rest n/a (§5, §9).
- `structure-review.md:29` St1: n/a (whole paper); this section's length: part 5, point 1.
- `structure-review.md:31` St3: applied (multipliers cited from §2.4: `thm:contracted`); nothing used before defined.
- `structure-review.md:34` St6: n/a (§8).
- `structure-review.md:35` St7: applied (as above).
- `structure-review.md:49` Hd1: applied (numbered subsections, `\paragraph` run-ins, `\emph` only for the four steps
  of the cube rule's proof).
- `structure-review.md:52` Hd4: n/a (headings of §2.4, §6.2, §9.4, §10); this section's heads are noun phrases.
- `structure-review.md:67` Mt4, `:68` Mt5: n/a (§9.4).
- `structure-review.md:73` Mt10: applied.
- `structure-review.md:104` En2: applied (4.20 deleted; no "proved on paper", no Lean remarks).
- `structure-review.md:105` En3: applied (four Result + Corollary pairs, the remarks gone).
- `structure-review.md:106` En4: applied to 4.14 (halving) and 4.2 (interval bound); **open** for 4.5
  (`thm:descent` keeps "let λ′ and k′ ≥ 0 be integers with …", part 5, point 3).
- `structure-review.md:108` En6: applied (4.13 a Proposition with its proof; 4.1 Result as published + Corollary with
  proof); 5.2, 9.1 n/a.
- `structure-review.md:109` En7: applied (4.7, 4.14: name only, credit once after the statement); rest n/a.
- `structure-review.md:112` En10: applied to 4.12; 8.5, 9.2, 9.3 n/a.
- `structure-review.md:114` En12: applied (4.2, 4.10, 4.13, 4.17, 4.18 and the block theorem restate their
  hypotheses in full; B.11 n/a).
- `structure-review.md:115` En13: applied (4.16, 4.22, 4.24: computation only).
- `structure-review.md:116` En14: applied ((a), (b), (c) in 4.18, 4.19, 4.21 and in halving); 8.x, 6.12, 9.2 n/a.
- `structure-review.md:117` En15: applied (4.2 a Lemma); 5.3, 8.6, 8.7 n/a.
- `structure-review.md:129` Cv4: n/a (front matter).
- `structure-review.md:148` Cv13: applied (no stock tags; the one computed count of this section left the text).
- `structure-review.md:150` Cv15: n/a (§1, §9).
- `structure-review.md:168` Cv23: applied here (the (9,8,−1) example once; no opening/closing boilerplate).
- `structure-review.md:197` Cv37: the section lost its counts and Lean notes; it is still long (part 5, point 1).
- `structure-review.md:241`: applied (4.1, 4.2 with B.12 and 9.4, 4.3).
- `structure-review.md:246`, `:252`: n/a (§9, App. B).
- `structure-review.md:261`: steps 3 and 6 applied to this section; the rest is global.
- `source-check.md:64`: the "see Lander Thms 4.17, 4.33" of the frozen heading of `thm:turyn` is gone (the Result is
  quoted from Pott); the sentence "for difference sets these parameters are excluded by Turyn's exponent bound
  [Lander Thm 4.33]" after `thm:block` is removed (part 3).
- `source-check.md:142` F1: applied (`\cite[proof of Thm.~5.1, Rem.~5.2]{flss}`).
- `source-check.md:243` P1: applied (Turyn's proof, see Pott Thm 2.4.11; read on p. 61).
- `source-check.md:256` P2: applied with a correction (part 5, point 6).
- `source-check.md:285` P4: applied (Pott Cor. 1.2.14 and Lemma 1.2.15 cited; Prop. 1.2.12 not).
- `source-check.md:297`: respected (no claim about Lander §4.4 at `thm:rigid`).
- `completeness-decisions.md:6` WP1.4: the `% C45` comment at `thm:turyn` is gone (the comment is `% C5, C13`).
- `completeness-decisions.md:9` WP1.7: n/a for the text (App. B, `tab:reach`); the old reach paragraph's "Ma's lemma
  repeated up the tower" is gone with that paragraph.
- `evidence-log.md:121`, `:143`: applied (the "smallest such case is (275,126,1)" claim and that computation are out).
- `evidence-log.md:126`, `:142`, `:144`: applied (the "no other criterion excludes it" clauses of `ex:halving`,
  `ex:cube` are out).
- `evidence-log.md:162`, `:189`: the 445-case count of `rem:ma-noncyclic` is out of the text (part 3).
- `evidence-log.md:203`: n/a (§9, §10) except its item 4 ("only-it" sentences), which no longer occur here.
- `support-audit.md:45`, `:49`, `:50`, `:52`, `:106`: n/a (Introduction, audit header).
- `support-audit.md:47`: the Introduction's bullet still matches `thm:sylow`(a) (statement unchanged).
- `support-audit.md:108`: the "Ours are …" list is out (part 3).
- `support-audit.md:109`: `thm:turyn` unchanged, now Corollary of `res:turyn`.
- `support-audit.md:110`: the elementary proof for j = 1 stays, as a paragraph after the Corollary.
- `support-audit.md:111`: Gokanakonda and the He–Wu remark are out (part 3).
- `support-audit.md:112`: the combination by the Chinese remainder theorem stays with Turyn's Lemma 3, Thm 6; "the
  combination with the box is ours", the count and the Lean sentence are out (part 3).
- `support-audit.md:113`, `:114`: `prop:box` restated (derivation below); Bhatia–Davis stays, the count is out.
- `support-audit.md:115`: Tan's numbering resolved: in the text on disk Result 2.3 is Kronecker's theorem and
  Result 2.6 is Turyn's lemma (part 5, point 2).
- `support-audit.md:117`: `res:descent` quotes Miller §3; McFarland 1990 "published form not checked".
- `support-audit.md:119`, `:120`: `thm:rigid` in group-ring notation; the λ = 0 credit stays once; "ours", count out.
- `support-audit.md:121`: `res:ma` quotes Tan Result 2.7; the thesis is cited as in the frozen heading (not opened);
  the pointer to Arasu–Hollon Thm 4.2 is dropped (not on disk), Pott Cor. 1.2.14 added.
- `support-audit.md:122`: the cyclotomic lemma of the Lean proof is out (part 3).
- `support-audit.md:124`: the bound p^b ≤ c for difference sets stays; the count is out.
- `support-audit.md:125`, `:126`: `prop:maedge` restated in full; its special case for a cyclic Sylow subgroup stays
  as a sentence of text (not formalized; no number); credits per source-check.
- `support-audit.md:127`–`:130`: `ex:ma-noncyclic` holds the set, what fails, and the decomposition over the four
  subgroups; the argument "D = 3X₁ + PX₂ would make D constant" is replaced by "neither the congruence nor the
  decomposition holds" (the decomposition implies the congruence); the count is out; the open question is one
  sentence.
- `support-audit.md:131`, `:132`: `cor:macomb` a Proposition with its proof; `thm:cw195` follows it.
- `support-audit.md:133`, `:134`, `:136`: `thm:halving` restated (derivation below); credits once after it.
- `support-audit.md:137`: `ex:halving`: computation only.
- `support-audit.md:138`: `cor:mod8` self-contained.
- `support-audit.md:139`: `prop:divided` keeps p ΣZ = s (frozen); the mismatch with the Lean form
  (p²(ΣZ)² = k + λ(v−1)) stays **open** for the Lean index.
- `support-audit.md:140`: credits kept in one sentence; "ours", the counts and the word "dies" out.
- `support-audit.md:141`: `eq:inversion` kept (label kept).
- `support-audit.md:142`, `:143`: `thm:smallexp` unchanged; `rem:smallexp` deleted (part 3).
- `support-audit.md:144`: credits kept; the counts and the clause on `thm:sylow` out (part 3).
- `support-audit.md:145`, `:146`: `thm:sylow` unchanged; "stated for signed difference sets nowhere" and the count out.
- `support-audit.md:147`: `ex:sylow`: one computation.
- `support-audit.md:148`–`:150`: `thm:cube` unchanged (letters x, y for a, b); the two Paley values printed (U6);
  "nowhere in print" and Lander's Table 6-1 out (part 3).
- `support-audit.md:151`: `ex:cube`: two computations, no provenance.
- `support-audit.md:152`: the reach paragraph is replaced by one closing sentence.
- `support-audit.md:244`: n/a (§7); for its writer: `thm:block` now reads p·a − S = η p^a (P − p)[h₀] on
  H = Z_{p^j} × K (old r = p^{j−1}, V = K, Y = a, Z = (pa − S)/p^a).
- `support-audit.md:272`, `:360`, `:375`, `:388`, `:411`, `:501`, `:574`: n/a (§9, §10, §12, App. A, App. B).
- `support-audit.md:345`, `:346`: `thm:cw195` moved in; "by halving" replaced by Corollary `thm:descent` with m = 2,
  b = 0 (U8).
- `support-audit.md:410`, `:494`: `rem:defect` is now a Lemma; its identity is formalized as
  `FibreBlock.sum_prim_sq` (part 5, point 5).
- `support-audit.md:412`: `thm:block` moved in, in the generality of `FibreBlock.IsSDS.block_cls` (part 5, point 4).
- `support-audit.md:455`: the unlabelled "only this criterion" claims of this section are out.
- `support-audit.md:499`: the cyclic-Sylow special case of `prop:maedge` is a sentence of text, still not formalized.
- `support-audit.md:503`: `rem:halving` absorbed; the Ma–Schmidt decomposition is treated as formalized;
  `rem:smallexp` deleted; `rem:defect`'s identity formalized, its bound is text.
- `support-audit.md:522`, `:526`, `:543`: McFarland 1990 via Miller; Ma's thesis via Tan and Pott; FLSS cited by the
  preprint's numbers (journal numbering still not seen).
- `support-audit.md:557`, `:565`, `:570`: as `:129`, `:143`, `:139` above.
- `b1-log.md:36`: applied (`% C45` gone; no reference to `rem:sc2` is left in this section).
- `b1-log.md:68`: applied (both "the search" pointers go to `app:searches`).
- `night1-results.md:184`: the E-pattern (C113) is not in this section; a pointer would fit after the paragraph that
  follows Lemma `rem:defect` ("… a is not constant on at most n/p^{2b} cosets of P").
- `handoff.md:40`: the source-check credits of this section are in (Turyn for `prop:maedge`, Arasu–Davis–Jedwab for
  the identity, Pott citations).
- `handoff.md:48`: `thm:rigid` claims only the signed form; n/a for the fold.

## 2. Statements

| Frozen | Now | Content |
|---|---|---|
| `thm:turyn` (Result 4.1) | Result `res:turyn` (Turyn; Pott Lemma 1.2.15) + Corollary `thm:turyn` (Turyn's congruence) with proof | unchanged |
| the j = 1 remark of the text | paragraph after the Corollary, with the proof | unchanged; "i ≥ 1" added to "p^i ≡ −1" (needed for y^{p^{2i}} to be a multiple of y^{p^i+1}; Lean has 0 < i) |
| `prop:box` (Prop. 4.2) | Lemma `prop:box` (interval bound) | restated, see below |
| `thm:selfconjvalue` (Result 4.3), `rem:selfconjvalue` | Result `res:selfconjvalue` (Kronecker; Tan Result 2.3) + Corollary `thm:selfconjvalue` (character values) with proof; remark gone | unchanged |
| `thm:descent` (Result 4.5), `rem:descent` | Result `res:descent` (McFarland; see Miller §3) + Corollary `thm:descent` (descent) with proof; remark gone | unchanged |
| `thm:rigid` (Thm 4.7) | Theorem `thm:rigid` (rigidity) | unchanged; notation: aa^(−1) = q² + μH, a = bH + εq[h₀] |
| `thm:ma` (Result 4.8), `rem:ma-general` | Result `res:ma` (Ma; Tan Result 2.7) + Corollary `thm:ma` (Ma's lemma for coset sums) with proof; remark gone | unchanged ("the subgroup of order p of Z_{p^j}" is "of H", the same subgroup) |
| `prop:maedge` (Prop. 4.10) | Proposition `prop:maedge` (the divisibility p ∣ λc), after `prop:divided` | unchanged, hypotheses in full |
| `ex:ma-noncyclic` (Ex. 4.11), `rem:ma-noncyclic` (Rem. 4.12) | Example `ex:ma-noncyclic` + one sentence; remark and its label gone | set, failing congruence, decomposition unchanged |
| `cor:macomb` (Result 4.13) | Proposition `cor:macomb` (several self-conjugate primes; see Turyn Thm 6, Lemma 5) with proof | unchanged, hypotheses in full |
| `thm:cw195` (Thm 9.4) | Theorem `thm:cw195` (a circulant weighing matrix), proof by `cor:macomb` | unchanged |
| `thm:halving` (Thm 4.14), `rem:halving` | Theorem `thm:halving` (halving), parts (a), (b); remark gone | restated, see below |
| `ex:halving` (Ex. 4.16) | Example | computation unchanged |
| `cor:mod8` (Cor. 4.17) | Corollary `cor:mod8`, after `prop:divided` | unchanged ("p = 2, b ≥ 1" is "4 ∣ n") |
| `prop:divided` (Prop. 4.18) | Proposition `prop:divided`, parts (a)–(c) | unchanged; the two sums over Z(y)Z(y+g) are the one equation p²ZZ^(−1) = n + λpc·H̄ |
| `rem:defect` (Rem. B.10) | Lemma `rem:defect` (variation along P) with proof, then a paragraph of text | see part 5, point 5 |
| `thm:block` (Thm B.12) | Theorem `thm:block` (block structure at n = p^{2a}) with proof | more general setting, see part 5, point 4 |
| `thm:smallexp` (Thm 4.19), `rem:smallexp` | Theorem, parts (a)–(c); remark deleted | unchanged |
| `thm:sylow` (Thm 4.21) | Theorem, parts (a), (b) | unchanged |
| `ex:sylow` (Ex. 4.22) | Example, one computation | (112,84,20) kept |
| `thm:cube` (Thm 4.23) | Theorem `thm:cube` (cube rule) | unchanged; p = x² − xy + y² (frozen: a, b), γ = γ₀ + γ₁ω (frozen: c = x + yω), contraction a (frozen: Y) |
| `ex:cube` (Ex. 4.24) | Example | both computations kept |
| `eq:inversion` | kept | Σ over χ ≠ χ₀ (frozen: ψ ≠ 1) |

### Restatement 1: the interval bound (`prop:box`)

Frozen: "under the hypotheses of Result 4.1 with q = p^j … In this setting let n ≠ 0. Then for s′ = s or s′ = −s and
some residue 0 ≤ t₀ < q the numbers S₁ = (s′ − Nt₀)/q and S₂ = (k + λ(c−1) − 2t₀s′ + Nt₀²)/q² are integers, and
S₂ ≤ (ℓ₋+ℓ₊)S₁ − Nℓ₋ℓ₊", with ℓ₋ = −⌊(c+t₀)/q⌋, ℓ₊ = ⌊(c−t₀)/q⌋.

New: D with n ≠ 0, a its contraction to H (order N, fibres c); the coset sums are congruent modulo an integer
q ≥ 1 and t₀ ∈ [0, q) is their common residue; then S₁ = (s − Nt₀)/q and S₂ = (k + λ(c−1) − 2t₀s + Nt₀²)/q² are
integers and the same inequality holds.

Derivation: (1) In the paper s = Σ_x D(x), so the frozen proof's choice "s′ = s and t₀ the residue of the coset
sums" is the new statement; it implies the frozen one (take that s′ and t₀). (2) With a(h) = t₀ + q·y(h):
Σ_h a(h) = s gives S₁ = Σ y(h); Σ_h a(h)² = n + λc = k + λ(c−1) gives S₂ = Σ y(h)². (3) |a(h)| ≤ c gives
ℓ₋ ≤ y(h) ≤ ℓ₊, and Σ_h (y(h) − ℓ₋)(ℓ₊ − y(h)) ≥ 0 is the inequality. (4) The hypothesis "coset sums congruent
modulo q" replaces "hypotheses of Result 4.1 with q = p^j"; the sentence after the Lemma says that Corollary
`thm:turyn` gives it for q = p^j and for a product over several primes (the frozen text said the same of the
composite modulus).

Difference to Lean: `not_hasSDS_of_box` is the test form (no set exists if `BoxOk` fails for both s′ = ±s and
all t₀; `BoxOk` also contains the parity S₁ ≡ S₂ (mod 2), a lower variance bound and non-constancy). The printed
form is `boxOk_of_congr` (for any integer vector a with q ∣ a(h) − t₀, |a(h)| ≤ c, not constant) applied to the
contraction; its integrality and inequality do not use non-constancy. The hypothesis n ≠ 0 is kept from the frozen
statement although the printed proof does not use it (Lean needs it for the non-constancy inside `BoxOk`). The
sentence after the Lemma states the test form in words ("if no sign of s and no residue t₀ …").

### Restatement 2: halving (`thm:halving`)

Frozen, part 1: h of order 2 with D(x+h) ≡ D(x) (mod 2); "let k′ ≥ 0 and λ′ be integers with 4k′ = k + λ and
2λ′ = λ"; then G/⟨h⟩ has a signed difference set with parameters (v/2, k′, λ′). Part 2: G = Z₂ × K, |K| odd, 4 ∣ n,
2 self-conjugate modulo exp K, "k″ ≥ 0 an integer with 4k″ = k − λ"; then there are Z with (v/2, k′, λ′) and T
with (v/2, k″, 0) on K with disjoint supports, D(0,y) = Z(y) + T(y), D(1,y) = Z(y) − T(y). Remark 4.15: these
integers always exist (formalized: `IsSDS.exists_halving_params`, `exists_halves_params`).

New (a): h of order 2 with the parity condition; then λ is even, 4 ∣ k + λ, and G/⟨h⟩ has a signed difference
set with parameters (v/2, (k+λ)/4, λ/2). New (b): G = Z₂ × K, |K| odd, 4 ∣ n, 2 self-conjugate modulo exp K; then (a)
applies to h = (1,0), and there are Z with (v/2, (k+λ)/4, λ/2) and T with (v/2, n/4, 0) in K, disjoint supports,
the same two equations.

Derivation: (1) By the remark, under the hypothesis of part 1 integers k′ ≥ 0, λ′ with 4k′ = k + λ, 2λ′ = λ
exist; so 4 ∣ k + λ, λ is even, k′ = (k+λ)/4, λ′ = λ/2, and frozen part 1 gives (a). (2) Under the hypotheses of
part 2 the remark gives k′, λ′ and k″ ≥ 0 with 4k″ = k − λ = n, so k″ = n/4, and frozen part 2 gives the sets
of (b). (3) "(a) applies to h = (1,0)": the two equations give D(0,y) − D(1,y) = 2T(y), so D(x+h) ≡ D(x) (mod 2)
(it is also Corollary `thm:ma` with p = 2, b = 1, H = G, as in the frozen proof).

Exact difference to Lean (for the index): `hasSDS_half_of_parity` and `halves_of_isSDS` take k′, λ′ (and k″) as
arguments with the hypotheses 4k′ = k + λ, 2λ′ = λ (4k″ = k − λ); the printed theorem is their combination with
`IsSDS.exists_halving_params` and `exists_halves_params`, which give the divisibilities and the integers. Lean's
part (a) is stated for a surjection χ: G → H with |G| = 2|H| and χ(h) = 0, h ≠ 0 (so H ≅ G/⟨h⟩). "(a) applies to
h = (1,0)" is not a separate Lean statement (it is the first step of `halves_of_isSDS`).

Proof steps: unchanged, except that the last step (T has autocorrelation n/4) is written with the ring
homomorphism ρ([h]) = −1 of Lemma `rem:fold` (ρ(D) = 2T, ρ(G) = 0) instead of "the contraction twisted by the
character of order 2"; this is the same map.

### Other converted formulas (each re-derived)

- `thm:rigid`: autocorrelation q²[g=0] + μ → aa^(−1) = q² + μH; "constant modulo q" → all coefficients congruent
  modulo q; b + εq[h₀] → bH + εq[h₀]. Proof: q²TT^(−1) = (a − a₀H)(a − a₀H)^(−1) = q² + μ′H, TT^(−1) = 1 + νH;
  coefficient of [0]: S = 1 + ν; trivial character: τ² = 1 + νN (frozen: τ² = S + (N−1)ν, the same); NS − τ² = N − 1.
- `prop:divided`(a): p²ΣZ(y)² = k + λ(pc−1) and p²Σ_y Z(y)Z(y+g) = λpc (g ≠ 0) → p²ZZ^(−1) = n + λpc·H̄
  (coefficient of [0]: n + λpc = k + λ(pc−1)).
- `thm:block`: Z = η(1_{h₀+P} − p[h₀]) → pa − S = η p^a (P − p)[h₀].
- halving: T has autocorrelation (n/4)[g=0] → 4TT^(−1) = n.
- Lemma `rem:defect`: proof by (p − P)(p − P)^(−1) = p(p − P) and (p − P)H = 0 (new, two lines; the frozen remark
  used the contraction lemma on H and H/P, which needs a signed difference set).

## 3. Removed from the text; must not be lost

**Credits to non-archival sources** (for the Introduction and the sources table):

- Gokanakonda's preprint, `\cite[Thm.~3.1]{gokanakonda}`: "For H = G, the case j = 1 with only p ∣ n was first stated
  by Gokanakonda, with this proof: if p ∤ v, p ∣ n and p is self-conjugate modulo exp G, all coefficients of D are
  congruent modulo p, so the support of D is empty or all of G. If v_p(n) is odd, no signed difference set meets
  these hypotheses [He–Wu Thm 3.2]; if it is even, the conclusion is the case H = G of Result 4.1, as 0 and ±1 are
  incongruent modulo every prime." The elementary (Frobenius) proof stays in the text without this credit.
- Gordon's online table of circulant weighing matrices (`gordon-cw-db`): "and so does Gordon's table of circulant
  weighing matrices" (CW(195,100) listed as open). The text keeps Arasu–Gordon–Zhang Table 10.
- Masselot's census: not cited in the frozen §4 (it is in `ex:n464`, which stays in the appendix).
- Miller's preprint is cited (`res:descent`), as the work order says.

**"Is ours", priority, novelty** (for the Introduction and the criteria table):

- Opening: "Ours are the box bound (Proposition 4.2), Ma at its edge (Proposition 4.10), the divided contraction
  (Proposition 4.18), rigidity for every λ and the signed form of halving (Theorems 4.7 and 4.14), and the three
  theorems of Section 4.3."
- `thm:turyn`: "the combination with the box is ours" (the composite modulus in the interval bound).
- `thm:rigid`: "the form for every λ is ours, and the proof above uses no characters".
- `prop:maedge`: "The proposition is ours"; "there the coefficients 0 and 1 force D = PZ, which is impossible, and
  for signed difference sets we use the autocorrelation of the contraction instead" (on FLSS).
- `thm:halving`: "The sources split a circulant weighing matrix as (1+[h])Z + (1−[h])T; the signed form with λ ≠ 0
  is ours."
- `prop:divided`: "The signed form with general c and λ, the congruence between the two levels and the tests are
  ours."
- §4.3 opening: "The three theorems are ours in the form stated; the classical results they extend are named after
  each."
- `thm:sylow`: "we found it stated for signed difference sets nowhere".
- `thm:cube`: "We found it nowhere in print; for (81,16,3) on Z₃⁴ Lander's table [Table 6-1] uses intersection
  numbers instead."
- `rem:defect`: "general c and λ are ours". `thm:block`: "The divisibility is Ma's [ma-thesis, ma-schmidt]; the block
  structure is ours." "For difference sets these parameters are excluded by Turyn's exponent bound [Lander
  Thm 4.33]."
- `thm:cw195`: "The method is not new; the statement, with its Lean proof, is." "The argument is Turyn's [Thm 6] and
  Ma's" (now visible from the proof, which cites the Proposition named after Turyn's Thm 6).

**Counts** (for the criteria table; macro names as in the frozen text):

- `thm:turyn` with a composite modulus: `\zrows{Z22}`. `prop:box`: `\lrows{BoxRows}`. `thm:rigid` (with the search):
  `\lrows{RigidRows}`. `thm:ma` (the bound): `\zrows{Z24}`. `prop:maedge`: `\zrows{Z35}`. `cor:macomb`: `\zrows{Z48}`.
  Halving with the condition modulo 8: `\zrows{Z29}+\zrows{Z37}+\zrows{Z40}+\zrows{Z69}+\zrows{Z32}`. `prop:divided`:
  `\zrows{Z39}+\zrows{Z42}+\zrows{Z43}+\zrows{Z63}`. `thm:smallexp` parts 1, 2, 3: `\zrows{Z17}`, `\zrows{Z18}`,
  `\zrows{Z19}`. `thm:sylow`: `\zrows{Z25}`. `thm:cube`: `\zrows{Z74}`. Block arguments (appendix):
  `\lrows{FibreRows}+\lrows{FibreQuotRows}`.
- `rem:ma-noncyclic`: "In general, applying Result 4.8 with the whole Sylow p-subgroup S in place of Z_{p^j} would
  rule out every case with p^b > 2v/(|S||K|), among them `\noLossExists{}` cases that have a set (a count over the
  table; computed, not checked in Lean)." (445; E29.)

**Lean facts** (for the index):

- `thm:turyn`: the j = 1 argument is `congr_of_autocorr`, repeated on the quotients by p for j > 1; the composite
  modulus is `not_hasSDS_of_compositeModulus`.
- `thm:selfconjvalue`: "Lean states the conclusion as the equivalent identity, on Z_d, between the projections of a
  and of εm[i] onto the characters of order d."
- `thm:ma`: "The proof needs that in every commutative ring an element x with Φ_{p^j}(x) = 0 has (x−1)^{φ(p^j)} and
  p dividing each other, as p and (ζ−1)^{φ(p^j)} are associates in Z[ζ_{p^j}]; Lean proves this for all p and j
  (`General.cyclo_cert`), and with it the congruence (`General.ma_dvd_contract_sub`) and the bound (`General.ma_le`)."
  The printed proof now goes through Results `res:turyn` and `res:ma`; the Lean proof does not.
- `prop:maedge`: `General.ma_dvd_lam_mul`, `IsSDS.dvd_lam_mul_of_ma`.
- `ex:ma-noncyclic`: `Tests.sds981_isSDS`, `Tests.MaNonCyclic.sds981_chi`, `…sds981_ma_noncyclic_fails`,
  `…sds981_not_modEq_on_coset`, `…sds981_eq_subgroup_sum`.
- `thm:halving`: see Restatement 2. `prop:divided`: "p ΣZ = s is stated as p²(ΣZ)² = k + λ(v−1)
  (`DividedDemands.sum`); part 2 states the existence of Z₂."
- `thm:smallexp`: "the three tests (`not_hasSDS_of_realChars`, `GaussKills`, `EisKills`) run over s′ = s and −s and, in
  part 2, over every R."
- `thm:sylow`: `General.sylow_odd_quot`, `General.exists_sq_of_two_quot`, `General.sylow_two_dvd_quot`,
  `General.sylow_two_not_dvd_quot`. `thm:cube`: `General.cube_rule`.
- `thm:block`: `FibreBlock.IsSDS.block_cls` "takes `CycloFacts p r` as a hypothesis, for any r > 0; for r a power of
  p it is `General.cycloFacts_pow`". Lemma `rem:defect`: `FibreBlock.sum_prim_sq` (new index row).
- `thm:cw195`: `cw195_100_not_hasSDS`.

**What the deleted Remark 4.20 (`rem:smallexp`) claimed**: "The proof gives the number as N·a(0), and in part 1 it
shows that n is a square, which Lean takes as a hypothesis; in part 2, R is the number of characters of H with
values in {±1}." (Both facts are now in the printed proof; the audit notes that "n is a square" is in Lean as
`General.exists_sq_of_two_quot`.)

**What the removed remarks on published forms said** (now replaced by the Results):

- `rem:selfconjvalue`: "The published form takes all nontrivial characters χ of Q at once: if −1 lies in the
  decomposition group of every prime divisor of m modulo exp Q, then χ(a) = ±mζ with ζ a root of unity. Result 4.3
  asks the condition only modulo the order d of the characters, and gives one sign and one i for all of them."
- `rem:descent`: "McFarland's descent holds for every m with n = m²n₁: if a(h) ≡ b (mod m) for all h and every value
  of a lies within m of b, then (a−b)/m is a signed difference set on H with n₁ in place of n. In Result 4.5 the
  congruence comes from Result 4.1, which is why m is a power of a self-conjugate prime; the set the proof builds is
  (a−b)/m."
- `rem:ma-general`: "… Under the hypotheses of Result 4.8 the coset sums satisfy this by Turyn's result (see
  [Gordon–Schmidt, Result 2.3]), and the congruence is the part of this form that we use." (The pointer to
  Gordon–Schmidt's survey, Result 2.3, is dropped; the text on disk has it as "Suppose that A ∈ Z[ζ_m] satisfies …".)

**Other sentences removed**:

- `thm:smallexp`: "[Part 1 with r = 1] as far as divisibility is concerned is contained in part 2 of Theorem 4.21";
  "On 2-groups with n = 4^e the ramification at 2 gives the slice profiles of Proposition `prop:sc2`" (now in the
  closing sentence, without the label).
- `prop:box`: "A refinement that also counts the nonzero values of D in each coset is Proposition `prop:marked`"
  (closing sentence, without the label).
- `thm:halving`: "A case dies when the halved case has no signed difference set, or when no pair (Z,T) exists
  (Example `ex:n464` in the appendix). On a quotient with fibres of size c > 1 halving is the case p = 2 of the divided
  contraction below."
- `ex:sylow`: "For an odd prime the smallest such case is (275,126,1) in Z₅ × Z₅₅: n = 5³ and the quotient Z₅² give
  25 ∣ s, but s = ±20." (The computation is right; "smallest" is false, evidence log item 7. The Lean index row of
  `ex:sylow` names `sylowRows2_not_hasSDS` for it.)
- `ex:halving`: "The case (36,15,6) is not in the table, and no criterion of Table `tab:reach` excludes (72,48,12)
  without the halving step." `ex:cube`: "Smaller, and excluded by no other criterion of Table `tab:reach`, is
  (81,20,1) …; Lean first settled that case with Result `thm:ils`."
- The subsection "The reach of the character criteria" (its list of appendix statements: `prop:marked`,
  `rem:defect`, `thm:defect`, `thm:block` with `prop:blockB`–`prop:blockquot`, `thm:rulee`, `thm:edge`,
  `cor:edgeblocks`, the Ma tower, `ex:n464`, `prop:sc2`).

**Text for Section 12** (the open question on Ma–Schmidt's lemma; the frozen Remark 4.12 and the last paragraph of
`drafts/fix/intro-material.tex`):

> Ma's lemma for a cyclic Sylow p-subgroup is a character argument and transfers (Corollary `thm:ma`). For a
> non-cyclic Sylow p-subgroup S, Ma and Schmidt [`ma-schmidt`, Lemma 3.2] (see [`schmidt-jaco`, Lemma 4.2]) prove the
> following: if a set D ≥ 0 has χ(D) ≡ 0 modulo |S|/exp S for every χ ≠ χ₀, then D is a sum Σ_{U∈R} U·X_U + K·Y over
> a family R of subgroups. The lemma is stated for a subset D of G, and its proof uses D ≥ 0. Whether its conclusion,
> or the exponent bounds built on it, hold for signed difference sets is open: we have neither a proof nor a
> counterexample. The signed difference set with parameters (9,8,−1) on Z₃² of Example `ex:ma-noncyclic` is not a
> counterexample. It shows only that the conclusion of Corollary `thm:ma`, with a single subgroup of order p, does
> not extend to a non-cyclic Sylow subgroup (nor does the form z = p^b X₁ + P X₂ of Result `res:ma`: D = 3X₁ + PX₂
> would make D constant on the cosets of P, since |D(x) − D(y)| ≤ 2, and then χ(D) = 0 for the characters nontrivial
> on P). It has the form that Ma and Schmidt's lemma concludes, a sum over the four subgroups of order 3; this
> decomposition is formalized (`Tests.MaNonCyclic.sds981_eq_subgroup_sum`; "proved on paper" in `intro-material.tex`
> is stale). The example contradicts no published theorem.

(The statement of Ma–Schmidt's lemma above is the frozen paraphrase; neither paper is on disk: "published form not
checked".)

## 4. Edits needed in files I may not touch

**Bibliography**: no new entry. `gokanakonda` is no longer cited from this section; `gordon-schmidt`,
`arasu-hollon`, `gordon-cw-db` neither. `tan` carries the numbering of arXiv:1610.01914v4 (the text on disk); the
journal version's numbers were not checked (the same holds for §2's `\cite[Result~3.2]{tan}`).

**New labels**: `res:turyn`, `res:selfconjvalue`, `res:descent`, `res:ma`. **Labels gone**: `rem:selfconjvalue`,
`rem:descent`, `rem:ma-general`, `rem:ma-noncyclic`, `rem:halving`, `rem:smallexp`. **Labels kept with a new kind**:
`thm:turyn`, `thm:selfconjvalue`, `thm:descent`, `thm:ma` (Result → Corollary), `prop:box` (Proposition → Lemma),
`cor:macomb` (Result → Proposition), `rem:defect` (Remark → Lemma). **Moved in**: `thm:cw195`, `thm:block`,
`rem:defect`.

Line numbers below are those of the working tree when this report was written (2026-12-02; the other writers'
files were changing, `census.tex` had already shifted by 8 lines against the freeze).

**Cut in `sections/census.tex`**: lines 486–502 (Theorem `thm:cw195`, its proof, and the paragraph "Arasu, Gordon and
Zhang list … with its Lean proof, is."). The paragraph before it (480–484) stays and should cite
Theorem `thm:cw195` of §4.2. Kind words there: "Result~\ref{thm:turyn}" (227, 312, 321, 402; 493 is inside the cut),
"Proposition~\ref{prop:box}" (228, 312, 402), "Result~\ref{thm:selfconjvalue}" (403), "Result~\ref{thm:ma}" (331, 443;
494 inside the cut) become Corollary, Lemma, Corollary, Corollary.

**Cut in `sections/technical.tex`**:

- 180–189, Remark `rem:defect`: remove; its uses become "Lemma `rem:defect`" (212, 316; 230 is inside the next cut).
  Lines 212 and 316 use "the defect of each coset is at most the total (p−1)n": that is the display
  Σ_C δ(C) = (p−1)n of the paragraph after the Lemma (δ is defined only there now, as a sum over pairs; the appendix
  needs the definition δ(C) = p Σ_{x∈C} a(x)² − (Σ_{x∈C} a(x))² repeated or cited). The introductory paragraph
  176–178 ("Each such coset costs a fixed share of a total of (p−1)n …") can stay, pointing to §4.2.
- 217–243: the sentence "At n = p^{2a} the defect sits on a single coset.", Theorem `thm:block`, its proof, the Lean
  comment, and of the paragraph 238–243 the sentences on the theorem ("The divisibility is Ma's …; the block
  structure is ours.", "For difference sets these parameters are excluded …"). What stays there, reworded: the
  sentence on Fourier inversion and the four arguments (`prop:blockB`–`prop:blockquot`), and "Two further criteria
  …".
- 247–249 ("Arguments on the block structure"): "ψ_i: G → Z_{r_i p} × V as in Theorem `thm:block`, with Y_i, S_i and
  Z_i = η_i(1_{h_i+P} − p[h_i])" must be matched to the new statement: H = Z_{p^j} × K with r_i = p^{j−1}, V = K,
  Y_i = a, Z_i = (pY_i − S_i)/p^a = η_i(P − p)[h_i]. The new theorem allows any K with p ∤ |K| and p self-conjugate
  modulo exp K; the appendix uses K = V = G/U.
- 356: "Theorem `thm:block` with p = 2 on each" (reference stays valid, now to §4.2).
- 305, 383, 589, 617, 764, 766, 985, 1008, 1017 (uses of `thm:rigid` with "b + εq[h₀]"): notation bH + εq[h₀].
- 335: "(they exist, Remark~\ref{rem:halving})" → Theorem `thm:halving`(a), which now states them. 168, 343, 1016:
  references to `thm:halving` stay valid (parts are now (a), (b)).
- 137–139 (`prop:marked`): "In the setting of Proposition `prop:box`" and "for each s′ ∈ {s, −s} and each t₀ either
  the conclusion of Proposition `prop:box` fails" lean on the old existential form; the Lemma now speaks of the
  actual s and t₀, and its setting is "coset sums congruent modulo q".
- Kind words: "Result~\ref{thm:ma}" (181, 186, 196, 211, 228, 314, 325, 340, 376, 707, 732, 765, 808, 945, 957) →
  Corollary; "Result~\ref{thm:turyn}" (383, 883, 1011) → Corollary; "Proposition~\ref{prop:box}" (137, 139) → Lemma;
  "Remark~\ref{rem:defect}" (212, 230, 316) → Lemma. Line 883 cites "the proof of Result `thm:turyn`, which uses only
  the autocorrelation": that is now the paragraph after Corollary `thm:turyn` (the j = 1 argument), not the
  Corollary's printed proof.

**Other files**:

- `sections/lines.tex` 82: "(Theorem `thm:block` in Appendix `app:technical`)" → in Section 4.2; 98: "Theorem
  `thm:block` with r = 1" → with j = 1, form η(P − q)[h]; 18: "Result `thm:ma`" → Corollary; 105: "Result
  `thm:turyn`" → Corollary, and "Δ = b + ε[y = y₀]" (Iverson bracket; §7's writer); 82, 105, 112: `thm:rigid` valid.
- `sections/problems.tex` 30: "(Remark~\ref{rem:ma-noncyclic})" → Example `ex:ma-noncyclic` (undefined otherwise);
  12: "Result `thm:ma`" → Corollary.
- `sections/introduction.tex` 27 (`thm:cw195`), 45 (`thm:sylow`), 50 (`thm:cube`): references stay valid.
- `sections/constructions.tex` 116: "Result `thm:ma`" → Corollary; 12, 209, 245, 257: `thm:halving` is now parts (a),
  (b); line 245 uses "TT^(−1) = k″" (k″ = n/4 in the new statement).
- `sections/method.tex` 61: "Proposition~\ref{prop:box} is `not_hasSDS_of_box`: …" → Lemma; the printed Lemma is now
  the direct form (`boxOk_of_congr`), the test form is `not_hasSDS_of_box`. 116: `thm:halving` valid.
- `sections/data.tex` 28 ("Result `thm:turyn`", "Props. `prop:box`, …"), 34 ("Result `thm:ma`"): kind words; 35, 40
  valid.
- `sections/appendix.tex` (index): kind words in rows 33 (`thm:turyn`), 34 (`prop:box`), 35 (`thm:selfconjvalue`),
  36 (`thm:descent`), 38 (`thm:ma`), 41 (`cor:macomb`); rows 37, 39, 40, 42–50, 93, 102 valid. New or changed rows:
  Lemma `rem:defect` ↔ `FibreBlock.sum_prim_sq`; `thm:halving` add `IsSDS.exists_halving_params`,
  `exists_halves_params`; `prop:box` add `boxOk_of_congr`; `thm:block` add `FibreBlock.block`,
  `General.cycloFacts_pow`; `ex:sylow` loses `sylowRows2_not_hasSDS` (the (275,126,1) computation is out); the four
  new Results have no Lean row of their own (they are formalized in the form of their Corollaries).
- `figures/ma-noncyclic.tex`, caption: 44 "Result~\ref{thm:ma}" → Corollary; 46 "(Remark~\ref{rem:ma-noncyclic})" →
  Example `ex:ma-noncyclic` (an undefined reference now); the sub-captions (a) and (b) run into each other in the
  standalone build ("(a) D and the cosets of ⟨(1,1)⟩(b) four cosets …").
- `figures/halving.tex`, caption: `\lean{Doubling.N448.hasSDS}` to remove (Cv12); 29: reference valid.
- `drafts/fix/intro-material.tex`: 47, 49, 56, 96, 100: "Result(s)" for `thm:turyn`, `thm:selfconjvalue`,
  `thm:descent`, `thm:ma` → Corollary; 102: "(Remark `rem:ma-noncyclic`; a direct computation, proved on paper)" is
  stale and its label is gone (see the text for Section 12 above).
- `drafts/fix-map.tsv`: `rem:ma-noncyclic` has destination s04 but no label there any more (the Example and one
  sentence); `compare.py` reports it as MISSING.
- `sections/primeonce.tex` (frozen line 4, "Results~\ref{thm:turyn} and~\ref{thm:ma} give congruences modulo p⁰"):
  the sentence is no longer in the working tree; if it returns, Corollaries.

## 5. Points of judgment and doubts

1. **Budget.** 4,975 words against about 4,000. Statements and proofs alone are about 3,590 (statements 1,560,
   examples 300, proofs 1,735, of which about 1,470 are proofs of the paper's own results); the running text is
   1,380.
   What costs words against the frozen text: every named statement of 4.2 restates the hypotheses of Ma's lemma
   (En12; about 30 words, six times), and the four Results quoted as published with the proofs of their Corollaries
   (about 500). No proof of ours was cut. Candidates for the appendix of further criteria, not moved:
   `thm:smallexp` with proof and credits (about 270 words; not used by a later proof of the main text);
   `res:descent` + `thm:descent` (about 290; used only for the remark after `thm:cw195` and in the appendix);
   `res:selfconjvalue` + `thm:selfconjvalue` (about 210; used by the image search of the appendix and cited in §9);
   `cor:mod8` (about 95); the j = 1 paragraph (about 75; but `technical.tex` 883 cites that argument). The first
   three together bring the section to about 4,200.
2. **`res:selfconjvalue` is Kronecker's theorem.** In the text of Tan on disk (arXiv:1610.01914v4), Result 2.3 is
   Kronecker ("An algebraic integer all of whose conjugates have absolute values equal to 1 is a root of unity") and
   Result 2.6 is Turyn's lemma. No source on disk states "χ(a) = ±mζ" as a numbered result (Tan uses it inside
   proofs: "one can use Result 2.6 and Result 2.3 to show that …", proofs of Thms 4.6 and 4.10 there). So the pair is:
   Result = Kronecker (Tan Result 2.3), Corollary = the frozen statement, proved from `res:turyn` and Kronecker. The
   proof is new text (standard): m ∣ χ(a) by Turyn for each prime power exactly dividing m; χ(a)/m and its conjugates
   have absolute value 1; a root of unity in Q(ζ_d) is ±ζ^i; the Galois action gives the same ε, i for all ζ.
3. **`thm:descent` keeps "let λ′ and k′ ≥ 0 be integers with m²λ′ = λc + |H|b² − 2bs, k′ = n₁ + λ′"** (En4's
   pattern; the work order asks for a restatement only at halving and the interval bound). Both conditions hold
   automatically: E = (a − bH)/m is integral with coefficients in {0, ±1} and m²EE^(−1) = n + (λc − 2bs + |H|b²)H, so
   for g ≠ 0 (H ≠ 0) the coefficient (λc − 2bs + |H|b²)/m² of EE^(−1) is an integer, and k′ = n₁ + λ′ is the number of
   nonzero coefficients of E. The statement "Then m² divides λc + |H|b² − 2bs, and (a − bH)/m is a signed difference
   set in H with parameters (|H|, n₁ + λ′, λ′)" would be the mathematician's form, but Lean
   (`IsSDS.hasSDS_divided`) takes k′, λ′ as arguments and has no separate lemma for their existence, so the restated
   form would need a dagger or a small Lean lemma. Left as frozen. (The scratch check found λ′ integral in all 344
   instances.)
4. **`thm:block` is stated more generally than the frozen B.12.** Frozen: V = G/U with U the Sylow p-subgroup,
   ψ: G → Z_{rp} × V inducing the quotient map on V, r a power of p. New: any quotient H = Z_{p^j} × K of G with
   p ∤ |K| and p self-conjugate modulo exp K (the hypotheses of Corollary `thm:ma`), n = p^{2a}. This is what
   `FibreBlock.IsSDS.block_cls` proves: its V is any finite abelian group with p^i·x = −x for all x (i > 0), its ψ
   any surjection G → Z_{rp} × V, r > 0 with `CycloFacts p r` (true for r = p^{j−1} by `General.cycloFacts_pow`); its
   conclusion is p·Y(z) − S(z) = p^a·η(1 − p·δ_{z,h₀}) for z ∈ h₀ + P and 0 otherwise, which is η p^a (P − p)[h₀].
   I read the Lean statements (`FibreRules.lean` 66–79, `FibreBlock.lean` 372–378), not the proofs. The frozen
   statement is the case K = G/U. Decision taken because Mt10 says "general" and the section's setting is
   H = Z_{p^j} × K; if the frozen form is wanted, replace "a quotient H = Z_{p^j} × K of G, where …" by the frozen
   hypotheses.
5. **Lemma `rem:defect` has no dagger.** The frozen remark says "proved on paper". Its identity is formalized:
   `FibreBlock.sum_prim_sq` proves Σ_z (p·Y(z) − S(z))² = p(p−1)n for every Y on Z_{rp} × K (r > 0, K any finite
   abelian group) with autocorrelation n·δ + μ. The Lemma is printed in exactly this form (with r = p^{j−1}; it
   needs neither a signed difference set nor self-conjugacy), which is also the form the proof of `thm:block` uses.
   The other half of the frozen remark (δ(C) is 0 or at least (p−1)p^{2b}; at most n/p^{2b} non-constant cosets) is
   not formalized as a statement; it stands as running text after the Lemma with its two-line argument, not as a
   numbered statement. If it should be citable, it needs a `corollaryd`.
6. **Credit to Arasu–Davis–Jedwab differs from the source-check's wording.** Read in Pott pp. 62–63: (2.21) and
   (2.22) combine to Σ(p·w_g − w_g²) = u²(p−1)/p^{2a} (the identity), and then "0 ≤ p·w_g − w_g² ≤ (p²−1)/4" gives
   (2.23), a *lower* bound w ≥ 4u²/(p^{2a}(p+1)) for the number of non-constant cosets. Our bound (δ(C) is 0 or
   at least (p−1)p^{2b}) bounds that number from *above*. So the text credits the identity to them and says that
   they bound the number of these cosets from below with it; it does not say "the identity and this bound are
   theirs". The credit "for λ = 0, c = 1, n = p^{2r}: Arasu–Ma Thm 3.1" is kept in the frozen words (the paper is not
   on disk; `scratch/r-credits3/pdf/am.pdf` is Ang–Ma 2005, a different paper).
7. **The four Results are quoted as published and are not themselves formalized.** By En3 they stand without a
   dagger ("the Result in the form of its Corollary"). For Kronecker's theorem and for the first sentence of
   McFarland's result (Hadamard difference sets) this reading is loose; `resultd` is the alternative.
8. **`res:ma`**: quoted from Tan Result 2.7. Pott's Cor. 1.2.14 is a different formulation (G ≅ H × P, the hypothesis
   only for the characters γχ with χ of order p^t); it is cited with "see" next to Tan. `ma-thesis` stays in the
   heading as in the frozen text and as §2 does for McFarland's thesis; no record shows the thesis opened.
9. **`res:descent`**: Miller writes "|K| is self-conjugate modulo exp(H)" and defines this for an integer by its
   prime divisors (his §2); the Result prints "every prime divisor of |K| is self-conjugate modulo exp H", and
   α, β for his a, b. Miller's is a preprint; cited because the work order says so.
10. **`prop:box` keeps n ≠ 0** although the printed proof does not use it (Restatement 1). A referee may ask why.
11. **Names**: `prop:maedge` is "the divisibility p ∣ λc" (the work order's "Ma's lemma at the bound p^b ≤ 2c" does
    not describe it: its hypothesis is b ≥ 1 and H ≠ Z_p); `thm:cw195` is "a circulant weighing matrix" (a heading
    with CW(195,100) in bold gave an overfull line); Lemma `rem:defect` is "variation along P"; "cube rule" is kept
    and introduced in the lead sentence ("We call the bound the cube rule").
12. **`ex:sylow`** keeps only the case p = 2, as ordered; part (a) (odd p, the half step for odd e) then has no
    example. The removed computation (275,126,1) is correct and could return without the word "smallest".
13. **`thm:cube`**: the integers are x, y (frozen a, b) because a is the contraction throughout the section; the
    Introduction's bullet names neither.
14. **A sentence that is not formalized stands in the text** after `prop:maedge`: "if the Sylow p-subgroup of G is
    cyclic of order p^j ≥ p² and p² ∣ n, then p ∣ λ" (the frozen text has it too; audit: no Lean name).
15. **Proof of `thm:sylow`(b)**: one clause added ("where again eφ/2 ≥ ℓφ + 1"): for p = 2 and exp H = 2, φ = 1 is
    not even, and the frozen "the argument above with e = 2w" silently used that e is even instead.
16. **Section 2 has no `sec:carryover` text any more**; the frozen references to it ("only the box changes, from
    [0,c] to [−c,c] (Section 2.4)") are replaced by one clause of the opening.

## Published statements quoted, with source and place read

| Result | Source read | Statement there |
|---|---|---|
| `res:turyn` | Pott 1995, Lemma 1.2.15, p. 24 (`scratch/lit-p2/pott-1995.pdf`, PDF p. 30, page image) | "Let A be an element in Z[G] where G is an abelian group. Let χ be a character of G of order w. If χ(A)χ̄(A) ≡ 0 mod p^{2i}, then χ(A) ≡ 0 mod p^i provided that p is self-conjugate modulo w." (self-conjugate: p^j ≡ −1 mod w′, w = p^e w′, p ∤ w′; same as §2's definition) |
| `res:selfconjvalue` | Tan, `reviews/R56/tan2018.txt` (arXiv:1610.01914v4), Result 2.3 | "Result 2.3 (Kronecker). An algebraic integer all of whose conjugates have absolute values equal to 1 is a root of unity." |
| `res:descent` | Miller, `scratch/r-mcfarland/lit/miller.txt`, §3, p. 5 (lines 227–233) | "McFarland [8] proved that if H and K are abelian groups of relatively prime orders such that \|H\| is even and \|K\| is self-conjugate modulo exp(H), then the existence of a Hadamard difference set in H × K implies the existence of a Hadamard difference set in H. More generally, he notes that if D is a difference set in a group H × K and if the image of D under ρ: Z[H × K] → Z[H] is of the form ρ(D) = aE + b(H − E) for some subset E ⊆ H and integers a, b, then E is a difference set in H [8]." |
| `res:ma` | Tan, same file, Result 2.7; Pott Cor. 1.2.14, p. 23 (page image) | Tan: "Result 2.7 (Ma [29]). Let p be a prime and let G be a finite abelian group with a cyclic Sylow p-subgroup. If Y ∈ Z[G] satisfies χ(Y) ≡ 0 mod p^a for all non-trivial characters χ of G, then there exist X₁, X₂ ∈ Z[G] such that Y = p^a X₁ + P X₂, where P is the unique subgroup of order p of G." Printed with H, z, b for G, Y, a. |
| credit at `prop:maedge` | Pott Thm 2.4.11 (Turyn), p. 61 (page image) | read; the proof passes to S/S′ and reads the coefficient of the identity of D″D″^(−1) modulo 2 |
| credit at Lemma `rem:defect` | Pott pp. 62–63, (2.19)–(2.23) (page images) | read; see point 6 |

**Published form not checked** (source not on disk; frozen wording kept, cited with "see" or as before): McFarland
1990 (through Miller); Turyn 1965, Thm 6 and Lemma 5 (`cor:macomb`), Lemma 3 and Thm 6 (Chinese remainder
combination), Thm 2, Lemma 8, Lemma 3, p. 334 (credits in 4.3), and the theorem behind Pott's Thm 2.4.11; Ma's
thesis; Ma–Schmidt Lemma 3.2 and Schmidt Lemma 4.2 (`ex:ma-noncyclic`; not restated in the text); Arasu–Gordon–Zhang
(remark after Lemma 2.5, Table 10); Tan Thms 4.6, 4.10, proof of Thm 4.22 (on disk, not re-read); Arasu 1998 Thm 4;
Schmidt–Smith, proof of Lemma 6.2; Ma–Schmidt JCTA Lemma 2.3; Arasu–Ma 2001 Prop. 2.3, Thm 3.11, Thm 3.1;
Feng–Leung–Schmidt–Smith (on disk, not re-read; numbers as in the source-check); He–Wu Thm 4.2, (4.2)–(4.3);
Gordon Lemma 5.2; Lander Lemmas 4.35, 4.36; Bhatia–Davis; Arasu–Davis–Jedwab 1995 (through Pott).
