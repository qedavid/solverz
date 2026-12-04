# Section 3 (new results) rewrite: notes (2026-11-28)

Decisions 5, 7, 7b, 7c, 10, 13, 18, 25b, 26, 30–34; findings F5, F6, F8, F9, F13, F14, F24. Edited: `sections/results.tex`
(rewritten), `sections/technical.tex` (new appendix "Technical criteria", input in `main.tex` after the appendix),
`appendix.py` and the regenerated `sections/appendix.tex`, `sections/preliminaries.tex` (moved statements deleted, one
sentence of rem:carryover), `sections/constructions.tex` and `drafts/constructions.tex` (references, PDS notation).
Not committed; no Lean built or edited.

Build: `python appendix.py` (82 statements, 9 cite General/) and `latexmk` (exit 0): 41 pages (section 3 on pages 5–19,
the technical appendix on 31–41), no LaTeX warnings, no undefined references or citations, 3 overfull boxes, all in
`sections/tables.tex` (Table settled, as before; the appendix table's are gone), 31 underfull boxes (3 in method.tex's
table, 28 in the appendix table's Lean-names column). The four section titles with math now use `\texorpdfstring`
(no hyperref warnings left).

## Order and tiering

Body (`results.tex`), subsections by idea, in this order: 3.1 Counting on the support (F13), 3.2 A prime dividing n once
(the slice lemma, F5), 3.3 Characters of p-group quotients (Sylow, cube, F8), 3.4 Field descent (unramified, inertia F6,
confinement), 3.5 Self-conjugacy and Ma's lemma (box, rigidity, halving F14, divided contraction, block structure),
3.6 Multipliers, 3.7 Lines (ILS identity, tomography at n = p², F9), 3.8 Channels and joins (Tan, signed Arasu–Ma,
dichotomy, the join identity). The old order was support, Ma, p-groups, multipliers, descent, lines, channels, slice.
`technical.tex` has the same subsections plus "Mod-q vanishing".

## Per statement

Lean names: the signatures read in `lean/SignedDifferenceSets/` (with `scratch/p2-work/a10a/leanidx.py`) or, for the
certificate templates, the module doc-strings. "General" = `lean/SignedDifferenceSets/General/` (root import pending; a
`% Lean: General… (General/, root import pending)` comment follows each such statement, and one is in appendix.tex).

| Label | Where | Change |
|---|---|---|
| thm:parity | body | Lean form: every g ≠ 0 is a difference of two zeros; d(d−1) ≥ v−1 (`IsSDS.exists_zeros_of_parity`, `not_hasSDS_of_supportParity`). "Odd number of times" and the planar case → rem:parity (proved on paper). Example ex:parity. |
| thm:planar | body | Lean form (`IsSDS.false_of_planarZeros`): for the zero set of an SDS with d(d−1) = v−1; σ³ = 1. Lean's extra hypothesis gcd(v, d−1) = 1 follows from d(d−1) = v−1 and is not printed (TeX comment). General planar sets → rem:planar (proved on paper, with the credits). |
| thm:complement | body | `General.complement_bounds`: "s ≥ 0" dropped; minus count k₋ (was m), μ′ (was μ), coset parameter r (was a). Example ex:complement. |
| thm:twotorsion | technical | unchanged up to notation (k₋, c₋, B for the old F). |
| thm:pdsconverse | body | Lean form: E = E^(−1), E a PDS (v, |E|, μ_P−1, μ_P) (`FullWeight.e_neg`, `e_add_N`). "G−E−[0] is a PDS, D is the set of rem:pds" → rem:pdsconverse (proved on paper). "Theorem pds(2)" → Remark rem:pds. |
| cor:fullweight | body | part 1 only (`not_hasSDS_of_d2`), with Lean's range 0 ≤ t ≤ v. |
| prop:exp27 (new label) | technical | old cor:fullweight(2) in Lean's form (`not_hasSDS_of_d3`: 27x = 0, an element of order ≥ 9). |
| thm:slice | body | `General.slice_lemma`, `slice_lemma_twist`; the field is 𝔽 (k is the weight). |
| cor:ruleP | body | "large primes; rule P"; |V| = w (was m), slice weights κ_j (was k_j), period group P_j (was H). Example ex:ruleP. |
| cor:ruleW | body | `General.slice_weights`, `slice_weight_class`: p any prime; "one class mod 2p" needs p odd. |
| thm:ruleR | body | `General.ruleR_multiplier`, `ruleR_slices_fixed`; wording "for every prime q ≠ p dividing n; each such q is prime to p|V|". Example ex:ruleR. Text: no positivity, infinitely many cases, stronger than Miller / Arasu–Xiang on its hypotheses. |
| rem:sliceh (new) | body | decision 30 / F24: the slice lemma over Z[ζ_h], proof sketch from R106 and theorems-beyond.md §2, the Butson consequence credited to the public repository (footnote URL, "not yet reviewed"); "not in Lean". |
| thm:sylow | body | General (`sylow_odd_quot`, `exists_sq_of_two_quot`, `sylow_two_dvd_quot`, `sylow_two_not_dvd_quot`): part 1 with p^e ∣ n; part 2: n = m², 2^w ∣ m ⇒ 2^min(t,w) ∣ s, and 2^w ∥ m, w < t ⇒ 2^(w+1) ∤ s. Proof adapted (≥ instead of = for the valuation). Example ex:sylow. |
| thm:cube | body | `General.cube_rule`, as stated; contraction renamed Y; "sharp" said. Example ex:cube. |
| thm:smallexp | body | Lean (test) form: N divides one of the listed numbers; in part 2 R ranges over 1 ≤ R ≤ N with N − R even (as `GaussKills`), n = m² a hypothesis in parts 1, 2. The identity N·a(0) = …, "n is a square" and the meaning of R → rem:smallexp (proved on paper). |
| slice profiles at n = 4^e | technical, prop:sc2 (new) | was an unnumbered paragraph: stated as "one active slice per direction" for a quotient Z_{2^l}, header "proved on paper", `% C93` (Lean has the search `not_hasSDS_of_sc2Row`). |
| thm:unram | body | modulus u, units z, ϕ → \phi; Lean's u > 1, n ≠ 0 added. |
| thm:inertia | body | `General.no_autocorr_inertia`, `General.IsSDS.no_contraction_inertia`; the sentence on t and w dropped; "(R102)" gone. Example ex:inertia. |
| rem:leungschmidt | body (from §2) | Leung–Schmidt's Theorems A, B as a remark "proved in" next to the inertia theorem, labelled as Theorems A and B; says neither is in Lean. thm:leungschmidt deleted: its part 1 is thm:inertia, its part 2 is thm:confinement. |
| thm:confinement | body | now the Lean form (`Confinement.mul_le_of_confined`, the text of the old thm:leungschmidt(2)) with the second half of the old proof. |
| prop:levels (new label) | technical | the old thm:confinement's per-case part: the level shifts y_g (`Confinement.exists_level`, `uniform`), t ≡ 1 mod pw. |
| thm:intchannel | technical | unchanged up to notation (u, z, P). |
| prop:box | body | Lean (test) form: for s′ = ±s and some t₀, S₁, S₂ integers and the bound; ℓ, u → ℓ₋, ℓ₊. |
| prop:marked (new) | technical | marked counts (C7) stated from `not_hasSDS_of_marked` and the module doc (weights α, β, γ, d, lower/upper form). |
| cor:macomb (new) | body | Ma's lemma with self-conjugate moduli (C29, `maCombRule`): the rule inside the CW(195,100) proof. |
| thm:rigid | body | q ≠ 0, |H| ≥ 2, q ≥ 1 as in Lean; Nb + εq = s (s = ΣD). |
| thm:halving | body | Lean form: (1) parity along h of order 2 and integers k′, λ′ ⇒ SDS (v/2, k′, λ′) on G/⟨h⟩ (`hasSDS_half_of_parity`); (2) on Z₂ × K the split D = Z ± T (`halves_of_isSDS`). The integrality of k′, λ′, k″ → rem:halving (proved on paper). General c → prop:divided (p = 2); the condition mod 8 → cor:mod8. The §2 halving paragraph merged into the header and the text after. Example ex:halving. Pointer to doubling in Section 5. |
| prop:divided (new) | body | the divided contraction (decision 33), from `IsSDS.exists_divided`, `exists_divided2`, `Ma.dvd_contract_quot_sub`, `IsSDS.prod_dvd_divided_sub`; credits Ma–Schmidt [ma-schmidt-jcta, Lemma 2.3], Arasu–Ma [arasu-ma01, Prop. 2.3, Thm. 3.11], Arasu [arasu98, Thm. 4] for p = 2, c = 1. |
| cor:mod8 (new) | body | 8 ∣ 2s − (k + λ(2c−1)) (C26, `DescentCert`). |
| ex:n464 | technical | unchanged ("Lean checks the search" added). |
| thm:edge, cor:edgeblocks | technical | maps π_i (was φ_W), 2^(α−1) (was m); thm:edge concludes "G/⟨h⟩ has an SDS" (Lean: `hasSDS_half_of_parity`); cor:edgeblocks keeps only the inequality (the vanishing on m cosets is in the proof). |
| thm:rulee | technical | theorem = first sentence (`RuleE.even_contract`); the rigid form is derived in the text from thm:rigid. |
| rem:defect (new) / thm:defect | body remark / technical | the defect identity with its proof → rem:defect (proved on paper); thm:defect is now the certificate Lean proves (`IsSDS.false_of_cosetWeights`: weights w₀…w₃, w_A, w_M). |
| thm:block | body | unchanged; "r a power of p" said, Lean's hypothesis (C) for (p, r) in a TeX comment. |
| prop:blockB, prop:blockM, prop:blockZ, prop:blockquot (new) | technical | the three short arguments after the block theorem and the program on a quotient (C57, C61), from the module docs of `FibreRules`, `FibreCount`, `FibreQuot`. |
| lem:pointmass | body | `General.pointmass`: "s ≥ 0" dropped, n = n₁n₂ (was n₁m), n₁ ∣ every coefficient of W; proof handles constant D. |
| thm:defectmult | body | Lean form (`IsSDS.exists_fixed_of_defect`): s an integer with s² = k + λ(v−1), n₁, n₂ > 0; conclusion "G has an SDS with the same parameters fixed by t". |
| thm:ramified | body | Lean form: the divisibility q^(E−1) ∣ W for every integer function (`RM.pow_dvd_cross_ram`), and its consequence with lem:pointmass at n₁ = q^(E−1). The second prime r → rem:ramified (proved on paper). The §2 Miller paragraph moved before it. |
| prop:ruleq | body | "forced cosets; rule Q"; order ℓ (was m), set M of multipliers. The §2 orbit-counting paragraph moved before it. |
| prop:fibreres, prop:crosslink | technical | unchanged up to notation (Fix(t), π, s for s′); a sentence says Lean proves the search's soundness. The fixed-subgroup congruences (C66) are the paragraph before. |
| prop:orbitfibres (new) | technical | orbit fibres (C67, C78), from the module docs of `OrbitFibres`, `OrbitImage`. |
| thm:periodpair | technical | group E × Z_r (was F), y = D₁ − D₂ (was v), norm N upright; "Q3a/Q3b" names dropped. |
| thm:ils, rem:ils | body (from §2) | moved to the lines subsection unchanged; the tomography paragraph (first global argument, F9) is new. |
| thm:tomosq | body | Lean form (`Tomography.not_hasSDS_sq`): s = pq a hypothesis; "p ∣ s always" after it. Example ex:tomosq. |
| thm:lineblocks, thm:z3z3, prop:ownership | technical | lineblocks: y ∈ V (was c), α_y, β_y, b (was a_c, b_c, t). z3z3: test form. ownership: unchanged, text says which two consequences Lean proves. |
| prop:ruleD (new) | technical | rule D (C85), from the module doc of `RuleD`. |
| thm:tan, rem:tan | body (from §2) | moved to the channels subsection unchanged. |
| thm:signedam, rem:arasuma | body | Lean form (`ArasuMa.exists_x0_of_a1Base` for every λ, `two_mul_sub_le`): the text of the old thm:arasuma with λ on the right and the 4-torsion condition; proof refers to Theorem tan. thm:arasuma deleted, its remark kept as rem:arasuma. |
| thm:dichotomy | body | contraction a, a_V (was F, F_V); Lean's n > 0, r ∤ n, p ≠ r, t ≡ q^f mod r stated. |
| eq:join, five joins | body / technical | identity and paragraph in the body; prop:join2 (C102), prop:join4 (C74), prop:join8 (C90), prop:halvedjoin (C98), prop:oddfibre (C99) in technical, from the module docs of `ChannelJoin`, `KleinJoin`, `Klein3`, `Z4Z2Join`, `HalvedJoin`, `OddFibre`. |
| prop:ruleT (new) | technical | rule T (C79, C83), from the module docs of `RuleT`, `RuleTQuot`. |
| prop:twoadic | technical | Lean form (`TwoAdicJoin.exists_normal`: the normal form, r ∤ β); the channel facts and the integrality tests in the text; "the bound T(q,r)" is now "we observe but do not prove". |
| prop:spike | technical | unchanged; a sentence says Lean takes the multipliers as hypotheses. |
| prop:modqsplit (new) | technical | the mod-q split (C47, C55, C62), from the module docs of `ModQSplit`, `QuotSplit`, `OrbitLattice`. |

## Deleted from preliminaries.tex

thm:leungschmidt with its paragraph and rem:leungschmidt; the subsection "Fourier analysis along subgroups" (sec:fourier,
referenced nowhere): thm:ils, rem:ils, thm:tan, rem:tan, the halving paragraph, thm:arasuma, rem:arasuma; the Miller
paragraph; the orbit-counting paragraph. A TeX comment lists where each went. rem:carryover: "every published result of
this section" → "… of this section and those quoted in Section 3" (it names Leung–Schmidt, ILS and Tan). Baumert's
paragraph stays (list 5 sends it to the method section, which was not in scope).

## Notation (list 6)

k₋ minus points; μ′ = v − 2s + λ; n = n₁n₂; |V| = w in the slice subsection; cyclic moduli u; ϕ as `\phi`, π/ψ for
homomorphisms; Fix(t); contractions a, Y (F only Schmidt's F and the cofactor in thm:unram); E × Z_r in the period pair;
y ∈ V for fibres; μ_P, λ_P for PDS parameters (also in constructions.tex and drafts/constructions.tex); 𝔽 for fields.
s is always Σ D (section 2), so s′ = ±s remains only where a test runs over both signs (prop:box, prop:marked).

## References fixed

results "Theorem pds(2)" → Remark rem:pds; constructions.tex and drafts/constructions.tex "Theorem pds(1)" → "Theorem pds";
citations of thm:leungschmidt → rem:leungschmidt (Theorems A, B) or thm:inertia / thm:confinement; the signedam proof cites
Theorem tan; `\lrows{DescentRows}` (undefined, decision 5a) replaced by the Solutions' counts
`\zrows{Z29}+\zrows{Z37}+\zrows{Z40}+\zrows{Z69}+\zrows{Z32}` (as in Table settled). Every `\lrows`/`\zrows` key used is
defined in build/numbers.tex (checked by script; an undefined key expands to nothing without an error).

## Examples (decision 10)

Rule: the smallest case of the table (instances.csv order) that (i) was Open in the database, (ii) is settled by the
criterion's own Lean row module and (iii) is killed by no other criterion of the reach scan (the unique reach of
data/reach.tsv, recomputed from data/reach-scan/matrix with curate_reach.py's kill sets; script
`uniq.py` in the session scratchpad, not kept). Where a smaller case meets (iii) only, the example says so.

| Theorem | Example | How found / check |
|---|---|---|
| thm:parity | (47,41,20) in Z₄₇: d = 6, 30 < 46 | smallest of 206 unique-and-own (ParityRows). Smaller unique: (11,9,4) in Z₁₁ (database: No, orbit exhaust). |
| thm:complement | (9,8,1) in Z₃²: s = 4, k₋ = 2, μ′ = 2, 2 ≤ 0 fails | smallest unique kill; Open in the database, Lean settles it by `Answer.N3` (direct check). Smallest unique-and-own (ComplementRows): (54,52,16) in Z₃×Z₁₈, Z₃²×Z₆: s = 30, k₋ = 11, μ′ = 10, 110 > 106. |
| cor:ruleP | (77,45,1) in Z₇₇: n = 44, p = 11, w = 7 | smallest of 41 unique-and-own (G3Rows). Smaller unique: (35,15,1) in Z₃₅ (database: No). |
| thm:ruleR | (69,64,25) in Z₆₉: t = 4, slices fixed on Z₂₃, κ ∈ {0,11,12,23}, 64 not a sum of three | smallest case of G3RRows; rule R is not in the reach scan, and no scanned criterion kills it. The three-line argument is mine (arithmetic checked by hand: 4 ≡ 3³ mod 23, 13⁵ ≡ 4 mod 69, s = 42); the Lean certificate (G3RRows) uses the same theorem with a search. |
| thm:sylow | (112,84,20) in Z₂×Z₅₆: m = 8, w = 3, t = 4, s = 48 | smallest of 59 unique-and-own; odd p: (275,126,1) in Z₅×Z₅₅ (first odd one in the unique list). |
| thm:cube | (243,45,2) in Z₃⁵: 43 = 7²−7+1, w = 1 | smallest of 26 unique-and-own (CubeRuleRows). Smaller unique: (81,20,1) in Z₃⁴, whose Lean certificate is the hyperplane tomography (not in the scan). |
| thm:inertia | (55,13,2) in Z₅₅: n = 11, e = 5 | smallest of InertiaRows; unique reach 0 (rule P also kills it); the example says so. |
| thm:tomosq | (147,134,85) in Z₇×Z₂₁: c = 3, s = 112, q = 16 | smaller of the 2 unique-and-own (TomographySquareRows). |
| thm:halving | (72,48,12) in Z₇₂ → (36,15,6) in Z₃₆, excluded by Theorem ma at 3 | smallest of 4 unique-and-own (HalfRows, "halved row off the table"); the case file (`HalfRows/Part01.lean`, `n941_not_hasSDS`) excludes the halved case by `maRule` at p = 3 on Z₉ × Z₄, as the example says. |

## Unsure of the Lean match (for the refuter's pass)

1. Technical statements written from module doc-strings, not from the definitions of the checks: prop:marked,
   prop:blockB, prop:blockM, prop:blockZ, prop:blockquot, prop:orbitfibres, prop:ruleD, prop:ruleT (condition 3 is my
   reading of "gaps M [g = 0, t ≠ 0]"), prop:join2, prop:join4, prop:join8 (its Z₄ × Z₂ sentence is vague), prop:halvedjoin,
   prop:oddfibre, prop:modqsplit. Each is printed as "if no … exists, then no SDS"; Lean proves the soundness of a specific
   search, which I take to decide exactly that. "Complete list" paraphrases `CosetRow` + `cosetListCheck` / `ListComplete`.
2. thm:z3z3: printed as the test "no u₁, u₂, u₃ ≥ 0 with u₁+u₂+u₃ ≤ |V| and the three relations"; this is
   `LineBudgets.excluded_spec` (read: matches, with s for |s|). Not unsure any more; `MapOk`/`SurjCert` of the row not read.
3. Statements still printed as the structure while Lean has only the search's soundness (scope.tsv "checker"):
   prop:fibreres, prop:crosslink, prop:ownership, thm:periodpair (norm identities), prop:sc2 (headed "proved on paper"),
   prop:levels (`Confinement.exists_level`, `uniform` not read), thm:intchannel, thm:lineblocks (hypotheses as in scope.tsv),
   prop:spike (extra multiplier hypotheses), thm:edge / cor:edgeblocks ((C) per r). A sentence after each says what Lean
   has, but the numbered statement is not the Lean theorem; decision 31 would make these remarks or tests.
4. prop:box, thm:smallexp: printed as the existence form whose contrapositive is Lean's test. `BoxOk` read: it is
   `MomentsOk` and the printed bound (`MomentsOk` itself not read; the printed "S₁, S₂ integers" is assumed to be part of
   it). `reachMod` / `gaussX` / `eisTraces` were not read (the printed sums are assumed to be what they enumerate).
5. thm:ramified's last sentence and thm:planar combine two Lean theorems (pow_dvd_cross_ram + General.pointmass; planar
   drops Lean's derivable gcd hypothesis); cor:mod8 is `DescentCert.Kills` read as a statement for s = ΣD.
6. thm:block: printed for U the Sylow p-subgroup and r a power of p; `Cls` was not read (Lean: any r > 0 with (C)).
7. prop:divided part 1 prints pΣZ = s; Lean has p²(ΣZ)² = s² and contract = pZ (equivalent with `sum_fibre`).
8. thm:halving part 2: Lean's hypothesis is 2^i x = −x on K (so |K| odd); printed "2 self-conjugate modulo exp K".
9. Hand-translated hypotheses kept from the section 2 rewrite: thm:signedam (A1Base), thm:confinement (T-conditions),
   thm:ils (incidence form): see drafts/prelims-lean.md.

## Unclear / for the caller

- `data/scope.tsv` was not touched; its labels thm:leungschmidt and thm:arasuma no longer exist, and the new labels
  (prop:exp27, prop:marked, cor:macomb, prop:divided, cor:mod8, prop:block*, prop:sc2, prop:orbitfibres, prop:levels,
  prop:ruleD, prop:ruleT, prop:join*, prop:halvedjoin, prop:oddfibre, prop:modqsplit) have no row. appendix.py no longer
  reads it (decision 31) and now checks that every cited name is declared in the library (last name component).
- The appendix table has two columns, statement → Lean names; the claims column is gone (7c). Say if it should stay.
- Section 4 (method.tex) and tables.tex still use "rule D", "Section sec:multipliers" for orbit fibres, and cite
  Theorem tan / ils by label (works; both now live in section 3). tables.tex could cite cor:macomb, prop:divided,
  prop:marked, prop:orbitfibres, prop:ruleD, prop:ruleT, the join propositions and prop:modqsplit instead of "§4".
- The reach table's rows keep their labels; "Marked counts" and "Divided contraction" still point to thm:turyn / thm:ma
  (data/reach.tsv), now better prop:marked / prop:divided.
- rem:sliceh cites the public Butson result by a footnote URL; refs.bib was not in scope. Add a bib entry if preferred.
- The intro of section 2 says quoted results are in section 2; Tan, ILS and Leung–Schmidt are now quoted in section 3.
- Doubling (decision 12) is only pointed to from the halving text (F14 places it in section 5).
- The counts next to Theorem tan ("Z91+Z98") and line tomography ("Z44+Z90") are taken from solutions.md / tables.tex.
- The body is not shorter than before (41 pages in all): the moved material is offset by the examples, the remarks, the
  three quoted results from section 2 and the newly stated rules.
