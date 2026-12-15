# Report appA1: Appendix A, part 1 (A.1 Counting conditions, A.2 Self-conjugacy and character values, A.3 Primes dividing n exactly once)

Output: `sections/new/technical-1.tex` (frozen: `sections/technical.tex` lines 1–417). Check tool, last run:
`built: build/fix-technical-1/section.pdf, 9 pages, 3736 words, 0 overfull lines` (no rule hits, no duplicate labels).
Frozen lines 1–417 by the same count: 3,965 words. Budget 3,300: **not met, 436 over** (part 5, point 1, says what
would go next). Pages looked at (`pdftoppm -r 70`): no overfull line, all displays fit.
Scripts: `scratch/appA1w/check_formulas.py` (converted formulas on 154 stored sets with v ≤ 130),
`scratch/appA1w/marked_320.py` (the numbers 306.4 and 304), `tighten1.py` with `pairs*.txt` (my own edit helper).

## 1. Items

### `drafts/fix/items-appA.md` (by source line)

| Item | Mark |
|---|---|
| review-decisions:12 (En2) | applied: B.2 `rem:planar` → one sentence; B.4 `rem:pdsconverse` → one sentence, its claim removed (part 3); B.10 `rem:defect` is Lemma in §4.2 since wave 1; no "proved on paper" left |
| structure-review:13 (sizes) | not applicable (information) |
| structure-review:50 (Hd2) | applied for the appendix: the `\subsubsection*` heads are `\paragraph`; the "reach" headings are main text |
| structure-review:73 (Mt10) | done in wave 1; the two pointer paragraphs are gone, the text refers to Lemma `rem:defect` and Theorem `thm:block` in §4.2 |
| structure-review:74 (Mt11) | applied: the opening says what the appendix holds and that the main text does not depend on it; online supplement: the user's call |
| structure-review:86, :87 (Ap1, Ap2) | not applicable (order of appendices, `main.tex`) |
| structure-review:104 (En2) | as review-decisions:12 |
| structure-review:106 (En4) | applied: `thm:planar` is "G has no signed difference set" (was "Let D be … then D does not exist"); `thm:edge` states the halved parameters (no "let k′, λ′ be integers with"); `prop:marked` "for each integer s′ with s′² = …". `thm:defect`, `prop:modqsplit` keep "let s be an integer with s² = k + λ(v−1)": no set is given there |
| structure-review:110 (En8) | applied: no "rule E"; names are descriptive |
| structure-review:114 (En12) | applied as the order says: "in the setting (M)", "as in Corollary thm:turyn" |
| structure-review:167 (Cv22) | applied: pointers only to Appendix `app:searches` (four) |
| structure-review:177 (Cv27) | applied: "slice" not used for `prop:sc2`; "kernel" only of homomorphisms; "owns" defined; "certificate", "budget", "Lagrangian bound", "lattice closing", "a case dies", "the box" gone |
| source-check:64 (Lander Thm 4.33) | kept with "see" (read through Davis–Jedwab only) |
| source-check:124 (A3), :198 (G1) | part 2 |
| source-check:224 (Pott §5.2) | not applicable any more: the sentence on the published results for planar sets left the text (part 3) |
| source-check:256 (credit of rem:defect) | done in §4.2 (wave 1) |
| source-check:277 (P3, rule B) | applied: "The counting over several quotients in Proposition `prop:blockB` is that of Arasu, Davis and Jedwab [adj95]; see [pott, Thm. 2.4.12]" |
| completeness-decisions:7 (WP1.5) | applied: the sentence on (320,306,162) with integer counts; 306.4 and 304 recomputed (`marked_320.py`) |
| completeness-decisions:8 (WP1.6) | part 2 (`prop:ruleT`) |
| support-audit:50 | not applicable here (Introduction); per-case statements in part 1: `thm:twotorsion`, `prop:exp27`, `ex:n464` |
| support-audit:388 | index, another file: rows in part 4 |
| support-audit:398, :401 | information |
| support-audit:403, :572 (thm:planar) | statement kept; Lean's extra hypothesis gcd(v, d−1) = 1 is derived in the printed proof (index note, part 3) |
| support-audit:404, :495, :530 (rem:planar) | sentence after the proof; Hall 1947 not cited (secondary only), "Hall and Mann; see [baumert, Thm. 4.3]" (Baumert read, R102) |
| support-audit:405 | count and the ProofXiv credit out of the text (part 3) |
| support-audit:406 (thm:pdsconverse) | kept, Theorem |
| support-audit:407, :496 (rem:pdsconverse) | not formalized, not needed: replaced by a one-line observation that needs no proof (part 5, point 4); its claim is in part 3 |
| support-audit:408 (cor:fullweight) | kept |
| support-audit:409, :541 (AJMP Thm 1.1) | kept once, frozen wording, "see"; **published form not checked** (not on disk; records C68, R105) |
| support-audit:410, :494 (rem:defect) | §4.2 |
| support-audit:413 | "divisibility is Ma's; blocks ours" out; the sentence on Turyn's exponent bound kept with "see [lander, Thm. 4.33]" |
| support-audit:414, :416, :417, :418, :498 | part 2 |
| support-audit:419 (thm:twotorsion, prop:exp27) | kept; AJMP and BvLS cited once, after `prop:exp27` |
| support-audit:420, :595 (prop:marked) | kept; WP1.5 sentence present |
| support-audit:421 (ex:n464) | kept; Masselot's census out (part 3) |
| support-audit:422 (thm:edge, cor:edgeblocks) | kept; "we found nothing like them in print" out (part 3) |
| support-audit:423 (thm:rulee) | kept; "nowhere in print" out; Ma–Schmidt credit kept, once |
| support-audit:424 (thm:defect, prop:blockB/M/Z/quot) | kept; "ours" out |
| support-audit:426–:435 | part 2 |
| support-audit:436 (prop:modqsplit) | kept; the description of the three ways the search ends is out (part 3) |
| support-audit:455 | not applicable (other sections) |
| support-audit:503, :507, :508, :564, :604 (list L, rem:sc2) | `prop:sc2` is a Proposition without dagger (formalized as `TwoPowerSlices.level_of_ac`) |
| support-audit:529 (Wilbrink, Arasu) | no longer cited in part 1 |
| support-audit:534, :538 | part 2; in part 1 Mann is cited through Baumert ("see") |
| support-audit:596, :597 | :596 part 2; :597 `rem:matower` keeps its label (a Remark) |
| b1-log:3, :13, :43, :47, :50, :62, :90 | history, not applicable |
| b1-log:19 | `rem:matower` kept; `prop:sc2` kept; the integer-count sentence kept; Masselot's sentence in `ex:n464` out (part 3) |
| b1-log:25, :83 | `prop:sc2` stays stated for f on Z_{2^l} (what Lean proves); the sentence on contractions follows it |
| b1-log:31 | opening rewritten again; `prop:spike`: part 2 |
| b1-log:34 | pointers to `app:searches` kept (ex:n464, sc2); the one of `prop:blockquot`'s paragraph went with the description of the search |
| b1-log:36, :39, :81 | scripts: part 4 |
| b1-log:68 | other files: part 4 |
| b1-log:86 | He–Wu Lemma 4.1 for the bounds on m_h kept; 306.4 and 304 now recomputed |

### `drafts/fix/appA-carry.md`

| Item | Mark |
|---|---|
| B.10, B.12 pointer paragraphs; "the block structure is ours" | applied: removed; the text cites §4.2 |
| "Arguments on the block structure" matched to the new `thm:block` | applied: H_i = Z_{r_i p} × V (r_i a power of p, so r_i = p^{j_i−1}), K = V, a_i for Y_i, Z_i = η_i (P_i − p)[h_i] with p a_i − S_i = p^a Z_i |
| `prop:marked` and the old existential interval bound | applied: "either S_1, S_2 of Lemma prop:box, formed with s′ in place of s, are not integers that satisfy the inequality of that lemma, or …"; setting = Corollary `thm:turyn` with q = p^j and n ≠ 0 (as `not_hasSDS_of_marked`) |
| line 883 (the j = 1 argument) | part 2 |
| `thm:rigid`'s notation bH + εq[h_0] | applied in part 1's two places (`prop:blockquot`, the paragraph after `thm:rulee`); the rest is part 2 |
| kind words | applied (Corollary `thm:turyn`, `thm:ma`, `thm:modq`, `thm:mcfarland`; Lemma `prop:box`, `rem:defect`; Theorem `thm:halving`(a), (b)) |
| new index rows (`thm:halving`, `prop:box`, `ex:sylow`, `rem:wilbrinkquot`) | other file; not mine |
| the E-pattern criterion enters; pointer in §4.2 | applied: Theorem `thm:epattern`; the pointer is an edit in `characters.tex` (part 4) |
| `thm:pdsconverse` and `res:onezero` | kept here, with the clause "E = E^(−1) is the symmetry used in Proposition res:onezero"; moving it into §3.3 stays the user's call |
| wave 2, Section 8 items (l. 919, `thm:lineblocks`, …) | part 2 or other files |
| wave 2, Sections 6 and 7 items | part 2 or other files |

## 2. Statements

No statement of part 1 carries a dagger.

| Frozen | New | Notes |
|---|---|---|
| Thm `thm:planar` (planar zero sets) | Theorem `thm:planar`, same name | "2 ≡ p^{f_p} mod exp G for every prime p ∣ d−1" written 2 ∈ M(d−1, exp G) (2.5); conclusion "G has no signed difference set with parameters (v,k,λ)". Formalized (`IsSDS.false_of_planarZeros`, with gcd(v,d−1) = 1 as a hypothesis) |
| Rem `rem:planar` (proved on paper) | one sentence after the proof; label gone | part 3; no reference to the label outside `technical.tex` |
| Thm `thm:pdsconverse` | Theorem `thm:pdsconverse` (the minus points for k = v−1) | unchanged |
| Rem `rem:pdsconverse` (proved on paper) | two sentences after the proof; label gone | part 3, part 5 point 4; no reference to the label elsewhere |
| Cor `cor:fullweight` | Corollary `cor:fullweight` | unchanged |
| Thm `thm:twotorsion` | Theorem `thm:twotorsion`, now after `prop:exp27` | unchanged |
| Prop `prop:exp27` | Proposition `prop:exp27`, now directly after `cor:fullweight` | "order 243, 27x = 0, an element of order ≥ 9" written "order 243 and exponent 9 or 27" |
| Prop `prop:marked` (marked counts) | Proposition `prop:marked` | setting and first alternative reworded (carry); the bounds are equation `eq:marked` before it |
| Ex `ex:n464` | Example `ex:n464` | hypotheses of `thm:halving`(b) named; Masselot out |
| (pointer to `rem:defect`) | lead of "Cosets of P counted by type" | δ(C) repeated as p Σ a² − (Σ a)² |
| Thm `thm:defect` (coset-type weights) | Theorem `thm:defect` | the bound pQ_0 − Q_1 printed as (p−1)n (equal) |
| (pointer to `thm:block`) | in the setting of the block arguments | — |
| Prop `prop:blockB` | Proposition `prop:blockB` | hypothesis "each r_i is 1 or divisible by p" dropped: r_i is a power of p in the setting (part 5, point 6) |
| Prop `prop:blockM` | Proposition `prop:blockM` | B(x) = \|U\| δ_{x,0} |
| Prop `prop:blockZ` (class count on Z_3^3) | Proposition `prop:blockZ` (a count on Z_3^3) | unchanged |
| Prop `prop:blockquot` | Proposition `prop:blockquot` | B = N′K_0 in Z[U]; "gcd(\|V\|, p) = 1" dropped (U is the Sylow p-subgroup); "at the chosen points of every fibre" → "for every g in a given subset of G (a finite check)" |
| Rem `rem:matower` (the Ma tower) | Remark `rem:matower` (Ma's lemma along the tower), now directly after `thm:defect` | kind kept (scripts refer to it as a Remark); formalized test `MaTowerCert.not_hasSDS` |
| — (claim C113) | **new** Theorem `thm:epattern` (normal form along P), with proof, no dagger | see below |
| Thm `thm:edge` (edge splitting) | Theorem `thm:edge` (parity from several cyclic quotients) | (A1) is equation `eq:edge`, in the group ring; halved parameters stated |
| Cor `cor:edgeblocks` | Corollary `cor:edgeblocks` | unchanged |
| Thm `thm:rulee` | Theorem `thm:rulee` (even coset sums) | unchanged |
| Prop `prop:sc2` (one active slice per direction) | Proposition `prop:sc2` (one nonzero difference) | f ∈ Z[Z_{2^l}] with ff^(−1) = 4^e + μ Z_{2^l} |
| Prop `prop:modqsplit` (the mod-q split) | Proposition `prop:modqsplit` (the alternatives modulo p) | q → p, F a finite field; the alternatives as signs ε_i with ε_1 = 1; "a finite check" |

**`thm:epattern` against Lean.** Printed: in the setting (M) with b ≥ 1, n′ = n/p^{2b}, Z = ā/p: there is E ∈ Z[H],
E ≥ 0, p^b E ≤ 2c, with a zero on every coset of P, a = (Z − p^{b−1}σ)∘π + p^b E, (1 − [u]) EE^(−1) = n′(1 − [u]).
This is `IsSDS.exists_epattern_root` (`lean/SignedDifferenceSets/MaEPatternRoots.lean`, read): its ζ is Z (conjunct
"the contraction along π∘φ is p ζ"), its (E1) for all g and d is the group-ring relation (d = 1 gives all d), and its
further conjuncts (|ζ| ≤ c, p Σ ζ = s, p² C_ζ = λpc + n δ, |Y| ≤ c) are the relations of Proposition `prop:divided`(a)
and Result `lem:contraction`, which the text cites. So the printed statement is the formalized one: no dagger. The
module is imported in the root (`SignedDifferenceSets.lean` l. 1944–1948); C113 says "root build pending": **I did not
build it and did not see `#print axioms`** (main session to confirm before the dagger is left off). Not formalized
and not printed as statements: (F2), (S1), (S2) in general (Lean has (F2) for 0/1 patterns and (S2) for coset sums
below p: `MaEPattern.sum_cosetSum_defect`, `cosetSum_pair`); the converse proposition of `scratch/epattern/proof.md`.
The sentence after the theorem ("the parameters are excluded if no pair (Z, E) …") is the criterion of the claim
file; in Lean only its E-only end is in the root (`EOnlyCert.not_hasSDS`, four cases), the full check is built but
not in the root (completeness-decisions l. 86).

## 3. Removed from the text, not to be lost

**Counts (macros), by statement.** `thm:planar`: `\lrows{PlanarZerosRows}` (all v = 343, d = 19). `cor:fullweight`
with `prop:exp27`: `\lrows{FullWeightRows}`. `thm:twotorsion`: `\lrows{TwoTorsionRows}`. `prop:marked`:
`\zrows{Z16}`; with integer counts `\zrows{Z38}` (one case). `ex:n464`: `\lrows{PairRows}`. `thm:defect`:
`\lrows{MaCosetCountRows}`. `prop:blockB`–`prop:blockquot`: `\lrows{FibreRows}` + `\lrows{FibreQuotRows}`.
`rem:matower`: `\zrows{Z64}`. `thm:edge` with `cor:edgeblocks`: `\lrows{EdgeSplitRows}`. `thm:rulee` (with the rigid
half): `\lrows{RuleERows}`. `prop:sc2` (search): `\zrows{Z73}`. `prop:modqsplit`: `\zrows{Z79}` (cyclic, exact
relations), `\zrows{Z80}` and `\zrows{Z81}` (lattice enumeration on a quotient and on orbits). `thm:epattern`
(E-only end): four cases, N16674, N16721, N41357, N61286 (no macro yet).

**Lean facts for the index.** `thm:planar`: `IsSDS.false_of_planarZeros` takes gcd(v, d−1) = 1 as a hypothesis.
`prop:marked`: `not_hasSDS_of_marked`; integer counts `MarkedCountsInt.not_hasSDS_of_counts`; Lean's first alternative
is ¬`BoxOk` (weaker than the printed "not integers satisfying the inequality", so the printed test follows).
`rem:matower`: `MaTowerCert.not_hasSDS`. `prop:sc2`: `TwoPowerSlices.level_of_ac`, from
`TwoPowerRing.two_pow_dvd_of_negacyclic` and `TwoPowerSlices.one_active`; the search `not_hasSDS_of_sc2Row`.
`thm:epattern`: `IsSDS.exists_epattern_root`, `IsSDS.exists_epattern`, `MaEPattern.sum_cosetSum_defect`,
`MaEPattern.cosetSum_pair`, `IsSDS.false_of_eOnly`, `EOnlyCert.not_hasSDS`. `prop:blockB`: the frozen hypothesis
"each r_i is 1 or divisible by p" (Lean allows any r with `CycloFacts`). `prop:blockquot`: Lean reads each fibre at
chosen points e_c + y_i; "for p = 2 the congruences are those modulo 2^{a+2}"; the search per fibre with an exact
cover of the maps. `ex:n464`: Lean checks the search (`n464_not_hasSDS`). The block identity `eq:blockinv` "which
Lean proves; a case file checks the value of B on its group".

**Credits and remarks on non-archival sources (for the Introduction or the sources table).**
- `thm:planar`'s cases "were excluded first, by another route, in [proofxiv-b, Cor. 2]: by Corollary rem:parity the
  zero set would be a planar difference set of order 18 in an abelian group of order 343, and there is none.
  Theorem thm:planar is the general criterion."
- `ex:n464`: "A set with parameters (27,14,5) on Z_3 × Z_9 was first posted in Masselot's census [masselot]."

**Priority statements removed.** "the proposition [prop:exp27], which excludes this case in the groups of exponent 9
and 27, is ours"; "the test [prop:marked], with real and with integer counts, is ours"; "the block structure is
ours"; "The four propositions are ours"; `rem:matower` "The divisibility is Ma's [ma-thesis]; the test is ours";
`thm:edge`, `cor:edgeblocks` "we found nothing like them in print"; `thm:rulee` "We found the rule nowhere in
print"; `prop:sc2` "The first step is Turyn's; the slice profiles and the budget are ours"; `prop:modqsplit` "The
vanishing is Corollary thm:modq; the split and its closing are ours"; C113: "the normalised E, (S2) and the factorised
search: ours as far as found (R124)".

**Removed remarks and sentences.**
- `rem:planar`: "no planar difference set Z ⊆ G with |Z| = d ≥ 2, 3 ∤ d, has 2 as a multiplier in this sense
  together with such a σ" (now only "The proof uses D only through the planar difference set Z"); "the published
  results for planar sets with multipliers 2 and 3 ([baumert, Cor. 4.4]) and for 2 ∥ n or 3 ∥ n (Wilbrink; see
  [pott, §5.2]) are different statements."
- `rem:pdsconverse`: "also P = G − [0] − E is a partial difference set with λ_P − μ_P = −1, and D = P − (G − P − [0])
  is the set of Result rem:pds built from it: using E = E^(−1), GE = |E|G and E² = |E|[0] + (μ_P − 1)E + μ_P(G − [0] − E),
  a direct computation gives PP^(−1) = αG + β′[0] − P for integers α, β′, and writing G = [0] + P + (G − [0] − P)
  shows that P has the parameters λ_P = α − 1, μ_P = α." Not formalized (support audit, list L candidates).
- `thm:edge`: "Condition (A1) is checked for each case by a permutation of kernel lists."
- `prop:blockquot`: "Lean runs the last test as a search per fibre with an exact cover of the maps; for p = 2 the
  congruences are those modulo 2^{a+2}."
- `prop:sc2`: "On a 2-group the profiles of active slices over all cyclic quotients must be consistent under the
  Galois group and fit the number k_− of minus points; Lean checks a search over them with a Lagrangian bound."
  The citation "Turyn [turyn, Lemma 6, Thm. 8]" for the ramified step (the proof now cites Result `res:turyn`).
- `prop:modqsplit`: "Lean closes a choice of alternatives in three ways. On a cyclic group with a multiplier, the
  vector lives on the orbits, and integer combinations of the congruences with coefficient sums below q hold exactly
  over Z and force the vector to be constant. On a quotient, and on the orbits of a multiplier, the congruences
  define a lattice, and a verified Fincke–Pohst enumeration lists its vectors of the right square sum and sum, none
  of which meets the conditions." (for the searches appendix: `data.tex` l. 36, 80 have it in short).
- `prop:marked`: "The test contains Turyn's congruence, the moments and the box bound."
- Old opening: "A statement of the form *if no … exists, then G has no signed difference set* is a test: the case
  file supplies the finite data, and Lean evaluates the test (Section sec:method-case)."
- Frozen l. 220–221, the pointer "Two further criteria of this subsection carry hypotheses checked case by case …".
- C113, not printed: (F2) Σ_C w(E|_C) = (p−1)n′ (it is the display after Lemma `rem:defect`, divided by p^{2b});
  (S1) E ≠ 0 on at most n′ cosets; (S2) for ḡ ≠ 0 the number of cosets h̄ in the support with h̄ + ḡ in the support
  is not 1; the converse (the criterion is exactly "no a on H with Result lem:contraction, Corollary thm:ma, the
  marked counts"); the 27 cases of R124 (23 need the full check).

## 4. Edits needed in files I may not touch

- `main.tex` l. 96: `\input{sections/technical}` → the two new files (`sections/new/technical-1.tex`, then part 2).
- **New labels:** `thm:epattern`, `eq:marked`, `eq:twotorsion`, `eq:blockinv`, `eq:edge`. **Labels gone:**
  `rem:planar`, `rem:pdsconverse` (referred to only inside `technical.tex`). Kind and label of every other statement
  unchanged; the order changed (`prop:exp27` before `thm:twotorsion`; `rem:matower` after `thm:defect`), so numbers
  shift. No new bibliography entry. Keys no longer cited by part 1: `hall47`, `proofxiv-b`, `masselot`,
  `wilbrink`, `ma-thesis`, `turyn` (all but the first three are cited elsewhere).
- `sections/characters.tex`: after the paragraph that follows Lemma `rem:defect`, a pointer to Theorem
  `thm:epattern` (carry); closing sentence l. 608–610: "the slice profiles of 2-groups at n = 4^e" → "cyclic
  quotients at n = 4^e", and add "a normal form of the coset sums along P".
- `sections/data.tex` l. 28: kinds ("Lemma prop:box, Proposition prop:marked"); l. 40 "slice profiles with a Lagrangian
  bound" (the word "slice", Cv27); l. 56 "the bounds … of Proposition prop:marked" can cite `eq:marked`; the three
  ways the search of `prop:modqsplit` ends and the search of `prop:blockquot` belong there if they are to stay.
- `overview.py` l. 500–506, 529 and `sieve.py` l. 190: names "Rule E", "Edge splitting … surjections with (A1)",
  "Slice profiles at n = 4^e … one active slice", "The Ma tower", "Mod-q split" against the new names ("Even coset
  sums", "(A.4)" = `eq:edge`, "Cyclic quotients at n = 4^e", "Ma's lemma along the tower", "The alternatives modulo
  p"); a row for `thm:epattern` (C113, four cases).
- `appendix.py` / `sections/appendix.tex`: row for `thm:epattern` (names in part 3); `thm:rulee` row is headed by a
  rule letter in comments only.
- `sections/method.tex` l. 51–54 describes `BoxOk`; `prop:marked` now refers to "the numbers S_1, S_2 of Lemma
  prop:box": consistent, no edit needed.

## 5. Points of judgment and doubts

1. **Budget.** 3,736 words against 3,300. The frozen mathematics (statements and proofs without counts, credits,
   Lean names, remarks) is about 3,500 words, and the new theorem with its proof and two sentences adds about 250.
   What I would cut next, in order: (a) the sentence on Turyn's exponent bound after `prop:blockquot` (22 words);
   (b) "We do not know whether such homomorphisms exist for every non-cyclic U" (12); (c) the (7,6,−1) sentence
   after `thm:pdsconverse` (24); (d) the paragraph on AJMP and BvLS (45); (e) the linear-programming sentence and
   the (320,306,162) sentence after `prop:marked` (60; the latter was decided as WP1.5); (f) Remark `rem:matower`
   as a remark (75; scripts use its label); (g) the paragraph after `thm:rulee` (the rigid half, 75: it is the
   second half of the criterion that settles its cases); (h) Example `ex:n464` (60; a case rests on it). (a)–(e)
   give about 160 words; the rest loses content.
2. **`thm:epattern` without dagger** rests on my reading of `MaEPatternRoots.lean`, not on a build (part 2).
   The name "normal form along P" is mine; the claim file says "E-pattern".
3. **Order changed**: `prop:exp27` moved before `thm:twotorsion` (the three statements for k = v−1 stand together);
   `rem:matower` moved to `thm:defect`; `thm:epattern` follows it, before the block arguments.
4. **`rem:pdsconverse` replaced, not transcribed.** The frozen remark proved (on paper) that the plus set P is also a
   partial difference set and that D is the set of Result `rem:pds` built from P. I print instead: "−D = 2E − G + [0]
   is the signed difference set that Result rem:pds builds from E", which is immediate from D = G − [0] − 2E and the
   theorem and gives the converse without an unformalized claim. The (7,6,−1) example is kept as one sentence
   (checked by `check_formulas.py`: E^(−1) = G − [0] − E).
5. **`rem:planar`**: the aside is one sentence; it no longer states the general nonexistence of planar difference
   sets under these hypotheses as a claim.
6. **Hypotheses dropped because the printed setting implies them**: `prop:blockB` "each r_i is 1 or divisible by p"
   (r_i is a power of p in the setting, as in the old `thm:block`); `prop:blockquot` "gcd(|V|, p) = 1" (U is the Sylow
   p-subgroup). Hypothesis made explicit: α ≥ 1 in the setting of `thm:edge` (the theorem needs 2^{α−1} maps).
   `prop:modqsplit`: "roots of unity of a field of characteristic q" is "F^× for a finite field F".
7. **Proof steps written differently** (each re-derived):
   - `thm:pdsconverse`: the expansion is displayed in the group ring,
     4EE^(−1) + 2(E + E^(−1)) = (v − 2 − λ) + βG (checked on stored sets).
   - `cor:fullweight`: the pairing is said with its fixed point x = y.
   - `thm:twotorsion`: last step in Z[E]: S² + 4S + 2[y_0] = 2 + 6E and (χ(S) + 2)² = 8 (frozen: B = 1 + χ(S),
     (B+1)² = 8); "R + g and R − g contain one minus point each" (frozen: "R + g").
   - `prop:marked`: the bounds Σ|a(h)| ≤ k ≤ Σ m̄(a(h)) stand before the statement as `eq:marked` (used four times).
   - Block arguments: the identity `eq:blockinv` is derived in one sentence from the definitions (it holds for any
     maps); frozen: "Fourier inversion … which Lean proves". `prop:blockZ`: added "B(x) = 27 δ_{x,0}, because every
     x ≠ 0 lies in 4 of the kernels" and "Σ_h a_i(h) Z_i(h) = 18" (the frozen proof used both silently).
     `prop:blockM`: S renamed T; "exact inversion" spelled as: the right side of `eq:blockinv` is |U| D(g).
   - `thm:edge`: proof in the group ring (K_i D has the coefficients a_i(π_i(x)); (A1) is
     (1 − [h]) Σ K_i = 2^{α−1}(1 − [h])).
   - `cor:edgeblocks`: added Σ T² = ¼ Σ (D(x) − D(x+h))².
   - `thm:rulee`: the two parity relations are displayed, and the proof says which terms cancel. **The frozen
     sentence "their sum … makes every coset sum on H even" was incomplete**: the sum of the two relations gives the
     cosets (1, y, w); for (0, y, w) the first relation is used again at y and y + 2. No change to the statement
     (Lean: `RuleE.even_contract`).
   - `prop:sc2`: x = (1 − [w]) f, xx^(−1) = 2·4^e (1 − [w]); the divisibility 2^e ∣ χ(f) is cited from Result
     `res:turyn` (2 is self-conjugate modulo 2^l by the definition of §2.1) instead of "2 is totally ramified …
     (Turyn, Lemma 6, Thm. 8)"; only the coefficient of [0] of the negacyclic autocorrelation is used.
   - `prop:modqsplit`: x ↦ D(−x) is D^(−1).
8. **Published statements and credits, with where read.** Baumert Thm 4.3 (Hall–Mann): through R102's report
   (`reviews/R102/report.md` l. 188–203), not the book itself. AJMP Thm 1.1: frozen wording, not on disk
   (**published form not checked**). BvLS (243,22,1,2): R34, R115 records. He–Wu Lemma 4.1: frozen credit
   (b1-log:86). Arasu–Davis–Jedwab via Pott Thm 2.4.12: source-check P3. Lander Thm 4.33: source-check:64 (through
   Davis–Jedwab). Arasu–Ma 2001 Thm 3.1: R124's literature section (text extracted there). Ma–Schmidt: frozen
   credit (R96 n04). I opened none of the source texts myself.
9. **"For difference sets the parameters that these propositions exclude are excluded by Turyn's exponent bound"**
   is the frozen claim about the cases settled; I did not check it against the table.
10. **`prop:blockquot`** is still a test described in words ("no choice of h_i, η_i makes the right side such a
    multiple of N′ for every g in a given subset of G"); the frozen "these congruences and bounds at the chosen
    points of every fibre" was no more precise. A referee may ask for a formula.
11. `ex:n464` says "a search … finds no such pair (Appendix app:searches)"; that Lean checks this search is only in
    part 3 (the guide: nothing in the text says what is in Lean).
