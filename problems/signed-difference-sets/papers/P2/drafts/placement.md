# P2 placement table for the structure of decision 49 (2026-11-29)

A proposal only; the user decides each call. Sources: `sections/*.tex` (113 numbered items), the drafts
`constructions.tex`, `open.tex`, `method.tex`, the record (`inventory-quick*.md`, `claims/`). Numbers: Settled / Reach /
Only it from `build/overview.tex` and `data/reach.tsv`; Settled for statements with no overview row from the Solutions'
row counts (`build/numbers.tex`, `zrows`), marked (Z…). Lean: the first (general) name of `appendix.py` CLOSER /
`sections/appendix.tex`; "—" none. Lengths: source lines of the unit (statement, proof, prose up to the next item) at
about 68 lines per page (`sec3-structure.md`); tables and figures added by hand.

Columns: **Now** current label (file) or claim ID; **What**; **Origin** classical DS / CW / earlier SDS / ours, with
citation; **New label** Result / Theorem / Proposition / Corollary / Lemma / Remark / Example; **Place** main or B;
**S / R / O** settled / reach / only it; **Lean**; **Why** one line for the main-vs-B call; ⚑ = uncertain, for the user.

Labelling rule used: **Result** = the statement is published (for DS, CW or SDS) and carries over unchanged or is
cited in the form we use; a signed version with hypotheses changed by us is a **Theorem / Proposition (ours: signed form
of X)**. ⚑ General: decision 49 names only "Result" and "ours"; the changed signed forms (about 15 items, e.g. halving,
Ma at its edge, the second multiplier theorem on G−D) sit between the two. Proposed: number them as ours, with the
classical source in the heading ("for difference sets: …").

Remarks headed "proved in" / "proved on paper" have no Lean row (appendix.py ENVS); a Lean-proved statement can move
to Appendix B but not become a Remark (`sec3-structure.md`).

---

## §2 Preliminaries

| Now | What | Origin | New label | Place | S / R / O | Lean | Why |
|---|---|---|---|---|---|---|---|
| `lem:square` (prelim) | s² = k + λ(v−1) | earlier SDS (Gordon L1.1) | Result | main | — | `IsSDS.sum_sq` | basic |
| `lem:translate` (prelim) | translates and −D | folklore | Result | main | — | `IsSDS.translate`, `IsSDS.neg` | basic |
| `lem:contraction` (prelim) | coset sums: box, moments, autocorrelation, parity | earlier SDS (He–Wu L4.1, Gordon L5.2; BJL VI.5.4) | Result | main | 14 small cases (Z1, Z2, Z26, Z41, Z33, with the lift of §10) | `abs_contract_le`, `IsSDS.contract_autocorr`, … | used by every criterion; Fig. contraction stays here |
| `thm:pds` (prelim) | PDS with λ_P − μ_P = 2 ⇒ P − [0] is an SDS | earlier SDS (He–Wu proof of Thm 5.3) | Result | main (§2 "bridges") | 7 sets (Z14; via `ex:pds`, §8) | `IsPDS.isSDS_minusZero` | the PDS bridge; §8 and the NL question use it |
| `rem:pds` (prelim) | PDS with λ_P − μ_P = −1 ⇒ P − (G − P − 0) is an SDS (k = v−1) | DS/PDS lit. (Hollon–Rangaswamy–Setlur Thm 4; HCG L3.1) | Remark (proved in) | main (bridges) | — | — (not in Lean) | bridge; points to the k = v−1 converse (B) |
| `rem:carryover` (prelim) | what carries over (character-only proofs) and what does not (steps using D ≥ 0); positivity only via G ∓ D at cost μ′ = v ∓ 2s + λ | ours (synthesis, F3) | Remark → section end, 1–2 pp | main | — | — | decision 49: ends §2; points to the failures (C108, C109, §6). Its present sentence calling "the published forms of Ma's lemma for non-cyclic Sylow subgroups" a step that does not carry over must change (decision 50, R110): it is open whether they hold, not a failure |
| (new text, frame.md) bridges DS → SDS, CW → SDS, the fold | how classical objects give SDS | classical | text | main | — | — | frame §2; `thm:pds` and `rem:pds` sit among them |
| (new) definition of μ′ and `eq:complement` | autocorrelation of G ∓ D | ours | text / equation | main | — | — | now inside `thm:complement`'s unit; the carry-over principle needs it first |
| (prelim §2.2 opening) | decomposition group, self-conjugacy | classical (Lander) | text | main (notation) | — | — | used by §4–§7; ⚑ or the opening of §4 |
| (new text) SDS beside DS, CW, PDS; Gordon's table and its counting | definitions, the database, the normal forms | earlier SDS (Gordon, He–Wu) | text | main | — | — | decision 49; material from intro §1 and `method.tex` "Cases and normal forms" |
| `tab:known` (`build/known.tex`) | table of the known results used | — | table | ⚑ §2, or folded into the intro's results-by-family table | — | — | its rows now spread over §3–§7; keep as an index or drop |

**Most important:** the contraction lemma; the carry-over principle (the paper's frame); the PDS bridge.
**Length now:** prelim 256 lines + Table known (~1 p) ≈ 4.5 pp, of which ≈ 2.7 pp are known results that move to
§4–§6. **New:** notation and basics ≈ 1 p, figure 0.4 p, SDS beside DS/CW/PDS and the table ≈ 1 p, bridges 0.3 p,
carry-over 1.5–2 pp: **≈ 4–4.5 pp**.
**Balance:** fine. The carry-over remark grows from 20 lines to 1–2 pages; it must not restate the failures in full
(they sit in §4 and §6), only point to them.

## §3 Counting conditions

| Now | What | Origin | New label | Place | S / R / O | Lean | Why |
|---|---|---|---|---|---|---|---|
| `thm:parity` (results) | v odd, λ even: every g ≠ 0 a difference of two zeros; d(d−1) ≥ v−1 | CW (Wallis–Whiteman, λ = 0); signed form ours (C8) | Theorem (ours: signed form) | main | 377 / 1,902 / 648 | `IsSDS.exists_zeros_of_parity` | headline counting criterion, large only-it |
| `rem:parity` (results) | equality d(d−1) = v−1 ⇒ zero set planar | ours | Remark (proved on paper) | main | — | — | 5 lines; motivates `thm:planar` (B) |
| `ex:parity` (results) | (47,41,20) in Z47 | ours | Example | main | — | — | example of a main theorem |
| `thm:complement` (results) | bounds on the minus points from 1 − D ≥ 0 | ours (C48) | Theorem | main | 57 / 1,161 / 388 | `General.complement_bounds` | first use of positivity via the complement; the carry-over principle cites it |
| `ex:complement` (results) | (9,8,1) in Z3² | ours | Example | main | — | — | example; prints (9,8,1) and the certificate case (54,52,16) (decision 35) |
| `thm:planar` + `rem:planar` (results) | d(d−1) = v−1 and an order-3 map x ↦ 2ʲx: no set | ours (C60; Hall–Mann counting in the remark) | Theorem; Remark (proved on paper) | **B** | 3 / 12 / 3 | `IsSDS.false_of_planarZeros` | one exact family, 3 cases (decision 43, approved) |
| `thm:pdsconverse` + `rem:pdsconverse` (results) | k = v−1, λ ≡ v−2 (4): the minus set is a PDS | ours (C68 D; with HRS/HCG for the converse direction) | Lemma (ours) | **B** | — | `FullWeight.e_neg`, `FullWeight.e_add_N` | a step for `cor:fullweight`, `prop:exp27` (decision 43); ⚑ could also sit in §2 "bridges" as a one-line pointer |
| `cor:fullweight` (results) | parity count on E for k = v−1, v odd | ours (C68 D2) | Corollary | **B** | 6 / — / — (Z67) | `not_hasSDS_of_d2` | one family, 6 cases (decision 43) |
| `thm:twotorsion` (technical) | no (256,246,182) on a group with Z2⁴ | ours (C49) | Theorem | B | 4 / 12 / 4 | `TwoTorsion.not_hasSDS` | single parameter set |
| `prop:exp27` (technical) | no (243,242,161) in exponent 27 | ours with AJMP (C68 D3) | Proposition | B | 1 (in C68 D3; ⚑ not a separate Z) | `not_hasSDS_of_d3` | single case |
| C104 (record, not in P2) | forced zeros: 2n ≤ 4·#free at one shift of a multiplier-fixed translate | structure Arasu–Ma 2001 Prop. 2.3 (odd q), DS bound Arasu–Ma 2001 Thm 2, Miller 2025; the signed counting forms ours; no Lander or Pott (R111) | Proposition (ours; credit R111) | main | 62 (Z102) / — / — | `IndexQ.not_hasSDS_of_forcedRow` | frame.md puts "forced zeros" in §3; simple, general, 62 cases |
| C105 (record) | the same with minus points: 2n ≤ #free + 3(k − s) | ours (no DS counterpart) | part (2) of the C104 Proposition | main | 23 (Z103) | `IndexQ.not_hasSDS_of_forcedSignRow` | one statement with C104; uses the signs, so a clean "signed" item |
| C106 (record) | split at an involution: w = D − D(·+p), \|W\| ≤ 2; split search | ours | Proposition | B | 2 (Z104) | `IndexQSplit.false_of_splitCheck` | 2 cases, a search |

⚑ C104–C106 need a multiplier-fixed translate (McFarland, §6); in §3 they come before the multiplier theorem is
stated. Either cite it forward (it is in §2's table of known results), or put them in §6 next to rule Q, which is
the same kind of orbit count. C105/C106 are in the root since 425657c9; the credit "to be confirmed by the refuter"
(R96) is still open.

**Most important:** support parity; the complement bounds; forced zeros (C104/C105).
**Length now:** results §3.1 ≈ 150 lines ≈ 2.2 pp (+ 3 overview rows); technical §B.1 ≈ 50 lines; C104–C106 not in
the paper. **New:** main ≈ 82 + 30 (forced zeros, with an example) ≈ 112 lines ≈ **1.7 pp, ≈ 2 pp** with a reach table;
B ≈ 2 pp (planar, full weight, 256, 243, the split).
**Balance:** short but sound: three criteria, two with large only-it (648, 388), so the section earns its place (F13).
⚑ Options: keep `cor:fullweight` in main as the k = v−1 example (≈ +0.6 p, against decision 43).

## §4 Characters and self-conjugacy

Order proposed: (a) Turyn's congruence and what follows from it; (b) Ma's lemma, its failure for non-cyclic Sylow
subgroups, and what follows from it; (c) characters of p-group quotients.

| Now | What | Origin | New label | Place | S / R / O | Lean | Why |
|---|---|---|---|---|---|---|---|
| *(a) Turyn* | | | | | | | |
| `thm:turyn` (prelim) | coset sums ≡ mod pʲ on a quotient where p is self-conjugate | DS (Turyn; Lander 4.17, 4.33); SDS He–Wu Thm 3.2 (C5, C13) | Result | main | 6,071 / 10,469 / 0 (with moments, Z8 + Z9) | `IsSDS.contract_congr_pow` | the family's base |
| C23 (record, not in P2 text) | Turyn with a composite self-conjugate modulus (CRT), with the box | DS (Turyn L3, Thm 6; Leung–Schmidt R2.5); the box combination ours | one sentence after `thm:turyn` (or Corollary if numbered) | main | 132 / 1,181 / 139 (Z22, "several self-conjugate primes") | `not_hasSDS_of_compositeModulus` | already counted under `thm:turyn` in the tables; the claim was never named (decision 46.4) |
| `prop:box` (results) | Turyn's congruence inside the box \|a\| ≤ c, variance bound | ours on Turyn (C14) | Proposition | main | 1,387 / 12,358 / 0 | `not_hasSDS_of_box` | most cases of any new criterion |
| `prop:marked` (technical) | marked counts per coset (LP on residues) | ours, on SDS counts (C7) | Proposition | B | 236 (+1, Z16 + Z38) / 13,098 / 224 | `not_hasSDS_of_marked` | certificate template (LP) |
| `thm:selfconjvalue` + `rem:selfconjvalue` (prelim) | n = m²: χ(a) = ±m ζⁱ on a cyclic image | DS/CW (Turyn; Tan R2.3) (C58) | Result; Remark (proved in) | main | 1 (Z62) | `ImageSearch.exists_tv_eq` | short; cited by the open-case analysis (§9). ⚑ could go to B with its one case |
| `thm:descent` + `rem:descent` (prelim) | McFarland's descent: (a − b)/m is a smaller SDS | DS (McFarland 1990; Miller §3); signed form changed (C94) | Result; Remark (proved in) | main | 6 (Z61) | `IsSDS.hasSDS_divided` | short, classical, a nice reduction |
| `thm:rigid` (results) | n = q², a constant mod q ⇒ a = b + εq[h₀] | CW (AGZ, λ = 0); λ ≠ 0 ours (C54) | Theorem (ours: signed form) | main | 12 / — / — (Z60 + Z105) | `Rigid.eq_rigid` | used 11 times in B; general structural lemma |
| *(b) Ma* | | | | | | | |
| `thm:ma` (prelim), first two conclusions | Ma's lemma: a(h+u) ≡ a(h) mod p^b; hence p^b ≤ 2c | DS/CW (Ma thesis L5.2; Tan R2.7; Arasu–Hollon 4.2); 2c for c: signed (C21) | Result | main | 1,457 / 4,607 / 9 | `General.ma_dvd_contract_sub`, `General.ma_le` | the family's base |
| C33 = `thm:ma`'s last clause | cyclic Sylow ≥ p², p² ∣ n ⇒ p ∣ λc ("Ma at its edge") | ours (method Ma's lemma + FLSS G/P step; no Pott credit, R111) | Proposition (ours), split off `thm:ma` | main | 151 / 2,020 / 80 | `General.ma_dvd_lam_mul`, `IsSDS.dvd_lam_mul_of_ma` | decision 44/inventory: now presented as if known; credit checked by R111 (Pott 1995 Thm 4.1.3 unsupported, dropped) |
| `rem:ma-general` (prelim) | Ma's full form z = p^bX₁ + PX₂ | DS (Ma L5.2) | Remark (proved in) | main | — | — | states what the failure below limits |
| `rem:ma-cyclic` (prelim) + C110 | the (9,8,−1) set on Z3² breaks the single-subgroup extension of Ma's lemma to a non-cyclic Sylow subgroup; the no-loss form would exclude 441 cases with a set; the set has Ma–Schmidt's form Σ U X_U, so **no published theorem fails**; whether Ma–Schmidt's form holds for SDS is open | the example and counts ours (C110, R110 SURVIVES for the single-subgroup form); non-cyclic form Ma–Schmidt 1995 L3.2 = Schmidt 1997 L4.2 | **Remark** (not a failure; decision 50), with R110's wording for its last sentences | main, right after `thm:ma` | — (441 computed) | `Tests.MaNonCyclic.sds981_ma_noncyclic_fails`, `…sds981_not_modEq_on_coset`, `…sds981_chi`, `Tests.sds981_isSDS` (cited in the text; a Remark has no Lean row) | decision 50, frame.md. ⚑ To give it a Lean row, print the Lean part as an Example and the Ma–Schmidt comparison as a Remark |
| `cor:macomb` (results) | Ma's lemma with extra self-conjugate moduli | DS (Turyn Thm 6, Lander) per R96 (C29) | Result ⚑ (now Corollary) | main | 11 / 763 / 6 | `maCombRule` | the argument behind CW(195,100) (§9); ⚑ credit moved to known, so "Result" or "Corollary, by Turyn's Thm 6" |
| `thm:halving` (results) | an involution with D(x+h) ≡ D(x) mod 2 halves D into two SDSs; converse = doubling | CW (Arasu Thm 4; Schmidt–Smith L6.2; Tan 4.22), λ ≠ 0 and general c ours (C26, C37, C74) | Theorem (ours: signed form) | main | 303 / 2,066 (parity form) + 1,555† (halved row) / 0 + 4 | `hasSDS_half_of_parity`, `halves_of_isSDS` | headline; doubling (§8) is its converse |
| `rem:halving` (results) | k′, λ′ always exist | ours | Remark (proved on paper) | main | — | — | 4 lines |
| `ex:halving` (results) | (72,48,12) in Z72 | ours | Example | main | — | — | example |
| `cor:mod8` (results) | 8 ∣ 2s − (k + λ(2c−1)) | ours (C26) | Corollary | main | 177 (inside halving's 303) | `not_hasSDS_of_maDescent` | Lean-proved, short, part of the halving count |
| `ex:n464` (technical) | no (54,46,10) in Z3 × Z18 via halving | ours (C37 b) | Example | B | 1 (Z37) | `n464_not_hasSDS` | single case |
| `prop:divided` (results) | divided contraction: coset sums on H/P divided by p (one and two levels) | ours on Ma (Ma–Schmidt L2.3, Arasu–Ma P2.3/T3.11, Arasu Thm 4 for p = 2, c = 1) (C28, C34, C36, C38, C39) | Proposition (ours) | main | 135 / 9,613 / 2,135 | `General.ma_exists_divided` | 2nd largest only-it of the paper |
| C63 (record) | the Ma tower as value lists | ours on Ma | inside `prop:divided`'s tests | B (one sentence) | 2 (Z64) | (in `DividedDemands` / `false_of_maDividedRes` ⚑) | ⚑ no statement names it; check which Lean name is C63's |
| `rem:defect` (results) | coset defects Σδ(C) = (p−1)n, δ = 0 or ≥ (p−1)p^{2b} | CW (Arasu–Ma 2001 T3.1, λ = 0, c = 1, n = p^{2r}); general ours | Remark (proved on paper) | B (with `thm:defect`, `thm:block`) | — | — | used only by `thm:block` and `thm:defect` |
| `thm:defect` (technical) | coset-type weights on a Ma quotient (LP) | DS (Arasu–Ma 2001 T3.1) + ours (c > 1, LP) (C46) | Theorem | B ⚑ | 77 / 7,238 / **1,008** | `IsSDS.false_of_cosetWeights` | certificate template; ⚑ only-it 1,008 is the 4th largest: at least a row in the family's reach table |
| `thm:block` (results) | n = p^{2a}: one coset of P carries the defect, in a fixed shape | ours (C57, C61) | Theorem | **B** ⚑ | 26 / — / — | `FibreBlock.IsSDS.block_cls` | every criterion on it is in B (sec3-structure "weaker"); ⚑ |
| `prop:blockB`, `prop:blockM`, `prop:blockZ`, `prop:blockquot` (technical) | pigeonhole on owners; fibre mass; class count on Z3³; blocks on a quotient | ours (C57 B, M1, Z2; C61) | Proposition ×4 | B | 26 together (Z65) | `false_of_blocking`, `false_of_mass`, `false_of_count3`, `FibreQuot.not_hasSDS_of_quot` | certificate templates |
| `thm:rulee` (technical) | rule E: even contraction on Z2² × V | ours on Ma/Turyn (C89) | Theorem | B | 25 / 72 / 28 | `RuleE.even_contract` | narrow family |
| `thm:edge` + `cor:edgeblocks` (technical) | edge splitting, non-cyclic Sylow 2; its block bound | ours (C68 A, E4c) | Theorem; Corollary | B | 45 (Z66) | `IsSDS.two_dvd_sub_of_edge`; `EdgeBlocks.not_hasSDS_of_blocks` | per-case hypothesis (the surjections) |
| *(c) p-group quotients* | | | | | | | |
| `thm:smallexp` (results) | a quotient of exponent 2, 4, 3: N divides s + mT, … | exp 2: He–Wu Thm 4.2 (r = 1) extended (C17); exp 4, 3 ours (C19, C20) | Theorem (ours; exp 2 extends He–Wu) | main | 654 / 270 + 408 + **10,624** / 0 + 0 + **4,491** | `not_hasSDS_of_realChars`, `…gaussChars`, `…eisensteinChars` | largest only-it of the paper (exp 3) |
| `rem:smallexp` (results) | what Lean takes as a hypothesis | ours | Remark (proved on paper) | main | — | — | short |
| `thm:sylow` (results) | Sylow divisibility p^{min(t,⌈e/2⌉)} ∣ s; p = 2 equality | ours on Turyn/He–Wu (C22) | Theorem | main | 222 / 2,020 / 66 | `General.sylow_odd_quot` | headline |
| `ex:sylow` (results) | (112,84,20) on Z2 × Z56 | ours | Example | main | — | — | example |
| `thm:cube` (results) | cube rule: 3-rank bound for n = pm², sharp at Paley GF(27), GF(243) | ours (C96) | Theorem | main | 26 / 214 / 123 | `General.cube_rule` | headline, sharp |
| `ex:cube` (results) | (243,45,2) in Z3⁵ | ours | Example | main | — | — | example |
| `rem:sc2` (technical) | n = 4^e: exactly one active slice | DS (Turyn L6) + ours (C93) | Remark (proved on paper) | B | 13 / 58* / 22 | — (tests: Z73 rows) | per-case test |

**Most important:** Ma's lemma (with the (9,8,−1) remark, C110) and the divided contraction
(only-it 2,135); halving; the exponent-3 characters (only-it 4,491); Sylow divisibility and the cube rule.
**Length now:** prelim 2.2 ≈ 100 lines + results 3.3 and 3.5 ≈ 540 lines ≈ 9.4 pp; technical ≈ 240 lines ≈ 3.5 pp.
**New:** main ≈ 420 lines + a reach table ≈ **6.5 pp** ((a) + (b) ≈ 4.3 pp, (c) ≈ 2.1 pp); B ≈ 3.6 pp.
**Balance:** the longest section, by a factor 2 over §5–§7. ⚑ Split as decision 49 allows: §4 "Self-conjugacy
and Ma's lemma" ((a) + (b), ≈ 4.3 pp) and §5 "Characters of p-group quotients" ((c), ≈ 2.1 pp), renumbering the
rest; or keep one section with three subsections. Moving `thm:selfconjvalue` and `thm:descent` to B would save only
≈ 0.5 p.

## §5 A prime dividing n once

| Now | What | Origin | New label | Place | S / R / O | Lean | Why |
|---|---|---|---|---|---|---|---|
| `thm:modq` (prelim) | mod-q vanishing ψ(D)ψ(D⁽⁻¹⁾) = 0 in characteristic q ∣ n | DS (Pott Prop 1.2.16; Lander §4.2) (C24) | Result | main ⚑ | 87 (+3) via `prop:modqsplit` (Z79–Z81, Z106) | `IsSDS.charSum_mul_charSum_neg` | the classical p ∥ n tool; ⚑ it needs only q ∣ n, so it could also open §4 |
| `thm:wilbrink` (prelim) | n ≡ 2 mod 4 (2 ∥ n), 2 a multiplier ⇒ 2k + 1 = v or 2k = v + 1 | DS (Wilbrink 1985, Arasu 1987); SDS form with our Teichmüller proof (C59; C95 on a quotient) | Result | main | 14 / 3,135 / **1,569** | `IsSDS.wilbrink_two` | the classical p ∥ n theorem, 3rd largest only-it; C95 (re-proves 20, 0 open) one sentence |
| `prop:modqsplit` (technical) | the mod-q split into exact relations, on quotients, on orbits, with lattice closing | DS (Turyn L3; duadic) + CW (Tan 2026 T4.2, λ = 0) + ours (C47, C55, C62) | Proposition | B | 87 + 3 (Z79–Z81, Z106) / — / — | `ModQSplit.not_hasSDS_of_modQ` | certificate template |
| `thm:slice` (results) | the slice lemma for p ∥ n, p ∥ v: slice sums and twisted slices | ours (C69; not in Lander §4.6) | Theorem | main | 132 with P, W, R (Z92) | `General.slice_lemma` | the section's topic |
| `cor:ruleP` (results) | rule P: v = pw, w + 2 ≤ p, p ∥ n ⇒ none | ours (C69 P) | Corollary | main | 41 / 704 / 437 | `Slice.not_hasSDS_of_large_prime` | clean, infinite family |
| `ex:ruleP` (results) | (77,45,1) in Z77 | ours | Example | main | — | — | example |
| `cor:ruleW` (results) | rule W: slice weights; a search | ours (C71) | Corollary | main | 55 / — / — | `General.slice_weights` | the slice lemma's second use |
| `thm:ruleR` (results) | rule R: a multiplier theorem for p ∥ n, gcd(v, n) = p | ours (C73; Lander T5.4, Arasu–Xiang do not apply) | Theorem | main | 36 / — / — | `General.ruleR_multiplier` | the main new multiplier theorem (F5) |
| `ex:ruleR` (results) | (69,64,25) in Z69 (rules R and W, and T by a search) | ours | Example | main | — | — | example |
| `rem:sliceh` (results) | the slice lemma over Z[ζ_h]; Butson matrices | ours (R106: S_h SURVIVES); credit to the public Butson result | Remark (proved on paper) | main ⚑ | — | — | decision 30 put it here; ⚑ or B / the open problems (sec3-structure optional) |

**Most important:** the slice lemma; rule R; rule P.
**Length now:** results §3.2 ≈ 135 lines ≈ 2 pp; prelim ≈ 15 lines; technical ≈ 27 lines. **New:** main ≈ 160 lines
+ a short opening on the classical p ∥ n results ≈ **2.5 pp**; B ≈ 0.4 p.
**Balance:** good; a self-contained topic. ⚑ `thm:inertia` (n = p) fits the title too; kept in §6 with Leung–Schmidt.

## §6 Field descent and multipliers

Order proposed (frame.md): (a) field descent; (b) multipliers: McFarland, then the failures (decision 50), then what
returns through G − D; (c) orbit counting.

| Now | What | Origin | New label | Place | S / R / O | Lean | Why |
|---|---|---|---|---|---|---|---|
| *(a) Field descent* | | | | | | | |
| `thm:fbound` (prelim) | Schmidt's field-descent bound φ(u)n ≤ uFc², chains | DS (Schmidt LNM 1797 Thms 2.2.8, 2.3.2); SDS Tan R2.12 (C32, C35) | Result | main | 83 (21 + 62, Z36) / 2,701 (one step) + 4,510 (chains) / 0 + 56 | `IsSDS.totient_mul_le_of_chain` | the family's base |
| `thm:unram` (results) | unramified descent via the multipliers 1 + Fj: stronger than Schmidt for gcd(u, n) = 1 | DS (Schmidt) improved; ours (C27) | Theorem (ours) | main | 259 / 2,859 / 0 | `IsSDS.totient_mul_le` | 259 cases, strengthens Schmidt |
| `thm:kronecker` (prelim) | Kronecker descent: contraction to Z_p fixed by t | DS (Arasu–Ma 1998 L1; Leung–Schmidt R2.5) (C51) | Result | main | 9 (Z75) | `IsSDS.exists_translate_fixed_of_prime` | short; ⚑ B-able (9 cases) but classical |
| (prelim paragraph) Baumert's spectral method | decides existence level by level on cyclic groups; used as a search | DS (Baumert) (C52) | text | §10 (searches) ⚑ | 11 (Z76) | (`spectral` certificates) | a method, not a criterion |
| `thm:inertia` (results) | no integer f on Z_pe with autocorrelation p[g=0] + μ (n = p) | DS (Leung–Schmidt Thm B; Lander's prime-order case) extended to integer functions; ours (C56) | Theorem (ours) | main | 44 / 58 / 0 | `General.no_autocorr_inertia` | headline (F6, the Lander link) |
| `ex:inertia` (results) | (55,13,2) in Z55 | ours | Example | main | — | — | example |
| `rem:leungschmidt` (results) | Leung–Schmidt Thms A, B restated | DS (Leung–Schmidt) | Remark (proved in) | main, shrunk to 2 sentences ⚑ | — | — | sec3-structure: full form to B saves ≈ 20 lines |
| `thm:confinement` (results) | p(p−1)n ≤ (u/p)(p²−1) when a translate is fixed mod P | DS (Leung–Schmidt Thm A) + ours bound (C72) | Theorem | **B** | 32 / 2,217 / 22 | `Confinement.mul_le_of_confined` | hypothesis checked per case by `prop:levels` (decision 43) |
| `prop:levels` (technical) | levels of the descent: the confinement hypothesis | ours (C72) | Proposition | B | (in confinement's 32) | `Confinement.exists_level` | per-case hypothesis |
| `thm:intchannel` (technical) | integer channels on Z_pw, n ≤ 4w | DS (Leung–Schmidt Thm B) + ours sign step (C76) | Theorem | B | 3 / 22 / 16 | `IntegerChannel.exists_level_sign` | 3 cases |
| *(b) Multipliers* | | | | | | | |
| `thm:mcfarland` + `rem:mcfarland` (prelim) | McFarland: gcd(v, n) = 1 ⇒ a translate fixed by every t ≡ p^{f_p} | DS (McFarland Thm 9.1; Lander 5.10); SDS Gordon T5.1, Tan R3.2 (C9, C15) | Result; Remark (proved in) | main | 4,223 (+1) (orbit exhaustion Z15 + Z27, Z108) | `IsSDS.exists_translate_fixed'` | the multiplier theorem that survives |
| (prelim paragraph) contracted multiplier theorem | the same on a quotient H with gcd(\|H\|, n) = 1 | DS (Lander Thm 5.6); CW (AGZ Thm 4.1) (C10, C16) | Result ⚑ (now unnumbered) | main | 716 (Z28, coset search) | (in `IsSDS.exists_translate_fixed`, C10's names ⚑) | 716 cases; ⚑ number it to give it a Lean row |
| C108 (record; draft `constructions.tex` §structure) | **failure:** Hall's First Multiplier Theorem and the multiplier conjecture fail for SDS: (217,112,12) 2 not a multiplier; (343,99,1) 2 > λ not a multiplier (gcd(v, n) = 49); λ = 0: CW(91,36) with gcd = 1, neither 2 nor 3 | ours (R109 SURVIVES; λ = 0 via Arasu–Seberry Thm 11); DS theorem Hall 1947 | Example (Lean), right after `thm:mcfarland` | main | — (computed statistics on the stored sets) | `Multipliers.N11602.not_isMultiplier_two`, `Multipliers.N31752.not_isMultiplier_two`, `Multipliers.CW91.not_isMultiplier_two`, `…CW91.not_isMultiplier_three` | decision 50: a headline failure. R109: "even with gcd(v, n) = 1" holds for Hall only at λ = 0 |
| C108 (Second Multiplier Theorem) | **failure:** (285,213,17), t = 7, n₁ = 49, gcd(49, 285) = 1, 49 > λ: 7 not a multiplier | ours (R109); DS theorem Hall, Menon (LMS14 Result 1.2) | Example (Lean), next to `thm:defectmult` (or with the one above) | main | — | `Multipliers.N21455.not_isMultiplier_seven` (also `…N21455.not_isMultiplier_two`) | the failure that `thm:defectmult` repairs through G − D |
| C109 | **failure:** Johnsen's −1 restrictions: parity (v, λ even) and the non-cyclic Sylow 2 hold, m ∣ gcd(v, k, λ) and 2^{s₁} ≥ k/λ + 1 fail: 60 / 60 / 49 / 10 over all sets (44 / 44 / 36 / 10 with exp G > 2) | ours (R110 SURVIVES); DS theorem Johnsen 1964 (Thms 3.1, 3.4, 3.5, Cor 3.6) | Example (Lean: (36,11,2) in C6², (64,22,6) in C2²×C4²) + counts labelled computed | main, after the C108 example | — | `Multipliers.Johnsen.N170.counterexample`, `Multipliers.Johnsen.N672.counterexample` | decision 50. The draft's counts (36, 10 of 44) must become 60/60/49/10 or "exp G > 2" (R110) |
| (new, R110) Johnsen's gcd theorem, signed | −1 a multiplier and n = m² ⇒ m ∣ gcd(v, s) (for s = k Johnsen's condition) | ours (R110, proved on paper) | Remark (proved on paper) ⚑ | main, after C109 | — (all 63 of our sets with −1 a multiplier and n square satisfy it; 45 of 478 with n square violate it, none with −1 a multiplier) | — (not in Lean) | the replacement theorem; ⚑ becomes a Proposition if Lean proves it (a few lines of Fourier inversion) |
| `thm:exempt` + `rem:exempt` (prelim) | self-conjugate primes dropped from the multiplier condition | DS (Gordon–Schmidt proof of Thm 3.1; Arasu–Xiang) (C25, C86) | Result; Remark (proved in) | main | 143 (Z31 26, Z51 117 ⚑ split) | `IsSDS.exists_translate_fixed_contract_selfConj` | short; enlarges the multiplier group |
| `thm:partial` + `rem:partial` (prelim) | partial multiplier theorem, last step via c − a ≥ 0 | DS (McFarland thesis; LMS14 T1.4; Gordon–Schmidt T3.1); changed (C50, C87) | Result (signed form) ⚑ | main | 31 (Z52) | `MF.exists_multiplier_of_partial` | its last step needs positivity: shows the carry-over principle at work |
| `lem:pointmass` (results) | the positivity step: n₁ divides every coefficient of W ⇒ W a point mass, via G − D | DS (Menon) adapted; ours (C65, C92) | Lemma | main | (in the two below) | `General.pointmass` | used by three theorems and §2 |
| `thm:defectmult` (results) | the Second Multiplier Theorem on G − D: n₁ > v − 2s + λ | DS (Hall, Menon; LMS14 R1.2), changed: ours (C65) | Theorem (ours: signed form) | main | 11 / — / — | `IsSDS.exists_fixed_of_defect` | repairs the failing theorem; headline idea |
| `thm:ramified` + `rem:ramified` (results) | divisibility at a ramified prime q ∥ v (Menon on G ∓ D); a second prime | DS (Miller Thm 7; Arasu–Xiang), changed: ours (C92) | Theorem; Remark (proved on paper) | main | 10 / — / — | `RM.pow_dvd_cross_ram` | the same route at a prime dividing v |
| *(c) Orbit counting* | | | | | | | |
| `prop:ruleq` (results) | rule Q: forced cosets of an element of odd order | DS (Arasu 1989; Gordon 2020 orbit counts) + ours (C91) | Proposition | main | 148 / 4,279 / 859 | `RuleQ.mul_le_unforced` | large only-it |
| `prop:fibreres` (technical) | fibre residues under a defect multiplier | DS (Gordon 2020, Arasu 1989) + ours (C101) | Proposition | B | 3 (Z59) | `FibreResidue.false_of_resSearch_fixed` | 3 cases, a search |
| `prop:crosslink` (technical) | cross-link on Fix(t); with C66's Fix(t) congruences | CW (Tan, AGZ λ = 0) + ours (C81, C66) | Proposition | B | 117 (Z55) | `not_hasSDS_of_linkRow` | certificate template; ⚑ C66 has no statement of its own |
| `prop:orbitfibres` (technical) | orbit fibres on a rigid image chain | CW (AGZ λ = 0; Gordon §5) + ours (C67, C78) | Proposition | B ⚑ | 350 (Z56) | `OrbitFibres.not_hasSDS_of_row` | a search template; ⚑ 350 cases, the most in B |
| `thm:periodpair` (technical) | the quadratic period pair on E × Z_r, r = 7, 11 | DS (Mann 1952) + ours (C97) | Theorem | B | 10 (Z58) | `PeriodPair.not_hasSDS_pair` | narrow family |

**Most important:** McFarland's theorem with the failures of Hall's theorems and of Johnsen (and the signed
m ∣ gcd(v, s)); the second multiplier theorem on G − D (the repair); the inertia theorem; rule Q.
**Length now:** prelim 2.3–2.4 ≈ 75 lines; results 3.4 and 3.6 ≈ 260 lines; technical ≈ 180 lines; the failures only in
the constructions draft (≈ 25 lines). **New:** main ≈ 360 lines + reach table ≈ **5.5 pp**; B ≈ 2.7 pp.
**Balance:** second longest. The failures add ≈ 0.7 p; shrinking `rem:leungschmidt` and moving `thm:kronecker` to B
saves ≈ 0.4 p. ⚑ If §4 splits, §6 could split too ((a) field descent ≈ 2 pp, (b) + (c) multipliers ≈ 3.5 pp).

## §7 Lines and channels

| Now | What | Origin | New label | Place | S / R / O | Lean | Why |
|---|---|---|---|---|---|---|---|
| *(a) Lines* | | | | | | | |
| `thm:ils` + `rem:ils` (results) | the Iiams–Liebler–Smith line identity; tomography on Z_p², Klein mod 4, hyperplanes | DS (Iiams–Liebler–Smith §2; Iiams §2) (C40–C43; credit corrected to known) | Result; Remark (proved in) | main | 276 (+2) / — / — (Z44, Z90, Z109) | `TomographyFlat.sum_contract_flat` | the first global argument (F9); figure `fig:lines` |
| `thm:tomosq` (results) | tomography at n = p²: cp < q + p − 1, p ∤ q + 1 ⇒ none | DS (Turyn L3, T12) + ours (C44) | Theorem | main | 15 / 20 / 2 | `Tomography.not_hasSDS_sq` | closed form, example |
| `ex:tomosq` (results) | (147,134,85) on Z7 × Z21 | ours | Example | main | — | — | example |
| `thm:lineblocks` (technical) | line blocks on Z_q² × V: k = Σ_y(Δ_y² + (q−1)(α_y + β_y)) | ours (C64) | Theorem | B ⚑ | 75 / 103 / **75** | `LineBlocks.IsSDS.fibreTypes` | closed form, all of its reach is only-it; ⚑ a main candidate |
| `thm:z3z3` (technical) | coset counts on Z3² × V, 9 ∣ n | ours (C70) | Theorem | B | 14 / 128 / 19 | `LineBudgets.not_hasSDS_data` | narrow family |
| `prop:ownership` (technical) | coset ownership pigeonhole | DS (McFarland 1989 line congruences) + ours (C75) | Proposition | B | 8 (Z85) | `not_hasSDS_pigeon` | search template |
| `prop:ruleD` (technical) | rule D: line signs | ours (C85) | Proposition | B | 7 (Z86) | `RuleD.not_hasSDS` | search template |
| *(b) Channels* | | | | | | | |
| `thm:tan` + `rem:tan` (results) | Tan's channel multiplier theorem | CW/SDS (Tan 2018 Thm 3.4, L3.3; Tan 2026 T5.4) (C53, C77, C82) | Result; Remark (proved in) | main | 23 / — / — (Z91 + Z98) | `IsSDS.exists_channel_twist` | used by every channel criterion |
| `thm:signedam` + `rem:arasuma` (results) | signed Arasu–Ma on Z_pw, n = p^e | CW (Arasu–Ma 2001 L3.2, T3.1, λ = 0), λ ≠ 0 ours (C88) | Theorem; Remark (proved in) | **B** ⚑ | 6 / — / — | `ArasuMa.exists_x0_of_a1Base` | 6 cases by a search (sec3-structure "weaker") |
| `thm:dichotomy` (results) | centre dichotomy on Z_p × Z_r | ours (C84) | Theorem | **B** ⚑ | 6 / — / — | `CentreDichotomy.dichotomy` | 6 cases (sec3-structure "weaker") |
| `prop:ruleT` (technical) | rule T: no channel on Z_p × Z_r | ours on Tan (C79, C83) | Proposition | B | 52 (Z87) | `not_hasSDS_sc`, `RuleTQuot.not_hasSDS_quot` | search template |
| `eq:join` + paragraph (results "Joins") | Fourier inversion over E: channels determine the contraction | DS (ILS inversion) + Tan's channels | text + equation | main | — | — | the idea behind the five joins |
| `prop:join2`, `prop:join4`, `prop:join8`, `prop:halvedjoin`, `prop:oddfibre` (technical) | the five joins (kernel 2, Z2², order 8, halved, odd fibre) | CW (Schmidt–Smith, Tan, ALMNR Type II) + ours (C102, C74 K, C90, C98, C99) | Proposition ×5 | B | 2, 23 (+1), 23, 7, 23 (Z99, Z88 + Z107, Z95, Z70, Z71) | `not_hasSDS_of_join1Row`, `…kleinJoinRow`, `…klein3Row`, `HalvedJoin.exists_halfPair`, `…liftJoinRow` | complete tests over lists |
| `prop:twoadic` (technical) | channels over a 2-group U × Z_r | ours (C80) | Proposition | B | 48 (Z89) | `TwoAdicJoin.exists_normal` | narrow family |
| `prop:spike` (technical) | the spike rule on Z2 × V (link to LMS 2009, F25) | CW (AGZ remark) + ours (C100) | Proposition | B | 11 (Z72) | `SpikeRule.even_of_spike` | narrow family; F25 goes to the open problems (§9) |

**Most important:** the Iiams–Liebler–Smith identity and line tomography (the global argument); Tan's channels.
**Length now:** results 3.7–3.8 ≈ 200 lines ≈ 3 pp; technical ≈ 365 lines ≈ 5.4 pp. **New:** main ≈ 130 lines + figure
≈ **2.3 pp**; B ≈ 5 pp (the largest B block).
**Balance:** main is short and mostly known results (ILS, Tan) with one new theorem (`thm:tomosq`). ⚑ To give it
more of its own: keep `thm:lineblocks` in main (closed form, 75 only-it, ≈ +0.4 p); keep one channel theorem in
main as its example (`thm:dichotomy`, 18 lines). Otherwise the B block for this family is twice the main text.

## §8 Constructions

Source: `drafts/constructions.tex` (replaces `sections/constructions.tex`; its three statements are the same labels).

| Now | What | Origin | New label | Place | S / R / O | Lean | Why |
|---|---|---|---|---|---|---|---|
| (new, F17) transfer theorem | lifting a set through a cyclic quotient (signed Dillon / Davis–Jedwab; Hagita–Schmidt folding) | DS (Dillon 1985, Davis–Jedwab, Hagita–Schmidt Thm 4.6) + ours | Theorem if its `--wfail` build and review pass, else one sentence ⚑ | main | transfer class 142 sets (109 order 2, 24 order 3, 1 order 4, 6 non-cyclic, 2 foldings) from the E4 search, the theorem reaches 116; it carries a stored set to 330 other existence cases, no open one (computed; not in Lean; R111) | ⚑ pending (scratch/transfer/) | frame.md lists it first in §8; status to check |
| `ex:pds` (constructions, draft) | Theorem `thm:pds` applied to PDS in new groups | earlier SDS (He–Wu Thm 5.3's step); the groups ours (C11) | Example | main | 7 (Z14) | `IsPDS.isSDS_minusZero` | the PDS bridge at work |
| `thm:rdsminus` (constructions, draft) | affine RDS: R − N is an SDS iff q = (n+1)² | ours on Bose's RDS (C18; three of Gordon's sporadic cyclic sets) | Theorem | main | 1 (Z21) | `IsRDS.isSDS_rMinusN_affine_sq` | general, an iff |
| `thm:rdscomb` (constructions, draft) | four signed combinations of an RDS | ours (C30; He–Wu Thm 5.6 is shape 1) | Theorem | main | 19 sets (Z23) | `isSDS_rMinusN_semiregular`, … | general family |
| `rem:doubling` (draft) | doubling (1+u)Z + (1−u)T, λ ≠ 0, weaker condition on T for non-split G; converse of halving | CW (Arasu–Leung–Ma–Nabavi–Ray-Chaudhuri 2006 Thm 2.3; AKKS 2010 Thm 4), extension ours (I21, R34 F3) | Remark (proved on paper) → Theorem when its general Lean proof lands (decision 29) ⚑ | main | 8 sets | — (each set checked directly) | F14: the symmetry with halving (§4) |
| `rem:skewpds` (draft) | skew Hadamard DS minus a PDS with λ − μ = −1 is an SDS; (243,121,40) | ours (R34 F5; not found in print) | Remark (proved on paper) | main | 1 set | — (set checked directly) | short, general identity |
| (draft text) the (64,22,6) sets on six groups | no (64,21,8,6) PDS there, so He–Wu Thm 5.3 does not give them | ours; Ma 1994 Thm 5.6(b) for Z4 × Z16 | sentence, labelled "a complete computer search … not checked in Lean" (decision 5d, A12b) | main (credits) | 6 (Z101) | — | credit precision |
| (draft) methods, credits, parameters (`tab:methods`, `tab:credits`, `tab:triples`) | how each set was found; known constructions behind them; the 163 new triples | ours + lit. (Feng–Momihara–Xiang, He–Chen–Ge, Singer, Paley minus BvLS PDS) | tables + text | main; `tab:triples` in an appendix ⚑ (A? a data appendix?) | 477 sets in all | — | decisions 14, 15 |
| (draft) Gordon's 2026-11-12 update | 105/106 of our existence cases decided independently; (120,51,2) is Gordon's | earlier SDS (Gordon 2026, forthcoming) | text | §8 credits, or §9 comparison ⚑ | — | — | frame.md: §9 "comparison with Gordon's update"; keep one sentence in §8 |
| (draft) an example | the (25,12,1) set in Z5² | ours | text (⚑ could be an Example with Lean `Answer.N49.hasSDS`) | main | 1 | `SignedDifferenceSets.Answer.N49.hasSDS` | readable entry point |
| (draft §structure) all genuinely signed; most without symmetry | 356 / 524 trivial multiplier, no DS parameters among the triples (computed) | ours (F16) | text, labelled computed | main, end of §8 | — | — | the multiplier-conjecture and Johnsen paragraphs and `tab:nonmult` leave for §6 |

**Most important:** the transfer theorem (if it lands); the RDS constructions; doubling.
**Length now:** `sections/constructions.tex` 108 lines ≈ 2 pp; the draft 228 lines + 3 tables ≈ 4.5 pp. **New:**
≈ 200 lines + methods and credits tables ≈ **4 pp** (+ `tab:triples` ≈ 2 pp in an appendix).
**Balance:** fine; three theorems and two remarks, the rest is reporting. ⚑ If the transfer theorem and the doubling
theorem both land in Lean, §8 gains ≈ 0.5 p and two numbered Theorems.

## §9 Census and open cases

Sources: `sections/tables.tex`, `sections/open.tex`, `drafts/open.tex`; `fig:open` moves to §1 (decision 42).

| Now | What | Origin | New label | Place | S / R / O | Lean | Why |
|---|---|---|---|---|---|---|---|
| `tab:settled` (tables) | cases settled per criterion | ours | table, regrouped by the families of §3–§8 | main | 18,605 + 477 = 19,082 | (instances.csv) | frame: "the sieve by family"; ⚑ add Z105–Z109 (13 cases, decision 36) to their rows, `tables.tex` lacks them |
| (decision 4) flow table | open → He–Wu → here → corrections → Gordon first / alone → still open | ours | table | §1 or §9 ⚑ | 22,459 → 19,082 → 3,334 | — | decision 4 puts it in §1; §9 can repeat the totals |
| corrections subsection (tables) + F20 | 17 listed-open cases already settled in print (14 + 1 + the 3 OneZero cases) | literature | text + table | main | 17 | the sets' `Answer.*` theorems | F20 |
| C107 (record, not in P2) | OneZero: k = v−1, n ≡ 1 mod 4 ⇒ s = 0 or n = m², m ∣ s | DS (Delsarte–Goethals–Seidel 1971; Arasu–Jungnickel–Ma–Pott 1994) | Result | main, in the corrections subsection ⚑ | 3 corrections | `IsSDS.sum_eq_zero_or`, `OneZero.not_hasSDS_of_oneZeroRow` | used once (decision 25b); ⚑ or §3 with the k = v−1 family |
| (draft) comparison with Gordon's update | Gordon's 2026-11-12 update decided 105 of our cases independently, agrees on all | earlier SDS (Gordon 2026) | text | main | 105 / 106 | — | frame §9; decision 1 |
| `thm:cw195` (tables) | no CW(195,100): an open entry of the CW table (AGZ) | ours (C31; the method Turyn Thm 6 on Z65 via `cor:macomb`) | Theorem | main, subsection "beyond signed difference sets" | 1 (Z100) | `cw195_100_not_hasSDS` | decision 23, F2. ⚑ or §4 right after `cor:macomb` as its application |
| C111 | local versus global: on the 107 hard rows no pair of quotients kills; a pair adds only if K₁ ∩ K₂ = 0, K₁ + K₂ ≠ G; all p + 1 lines kill the 9 Z_p² rows | ours (R110 SURVIVES; ILS sieve known) | Remark (proved on paper, with a computation) | main, in "why they are open" | — | — | decision 46.6, frame §9 |
| (draft) open cases: bands, typology `tab:opentypes` | by order; the first hypothesis that fails (gcd(v, n) = 1: 1,139 …) | ours (F10) | text + table | main | 3,334 | — | decision 16 |
| (draft) searches on the open cases | 648 exhaustive "none" (not checked in Lean), 494 non-exhaustive | ours (F19) | text with the two labels of decision 5d | main | — | — | decisions 5d, 27 |
| (draft) a worked case (45,33,2) | where each tool stops | ours | text | main | — | — | decision 16 |
| (draft) an open existence question (NL family) | NL_{2^m}(2^{m−1}+1) PDS: known m ≤ 6, open from m = 7; our O33 | lit. (Calderbank–Kantor, Dissett, Kohnert) + ours (O33) (C11, C12) | text | main | — | `O33.hasSDS` | decision 19 |
| (draft) open problems list | 6 items + the ten twins (F18) + LMS 2009 (F25) | ours | enumerate | main, end of §9 (no discussion section any more) ⚑ | — | — | decision 6's discussion is not in decision 49's outline |

**Most important:** the census table by family with the totals; the open cases and why they are open (with C111).
**Length now:** `tables.tex` 101 lines ≈ 2.3 pp with `tab:settled`; `open.tex` 28 lines; the draft 182 lines + a table
≈ 3.5 pp. **New:** ≈ **6 pp** (census 2.5, corrections and Gordon 0.7, CW(195,100) 0.3, open cases 2.5).
**Balance:** fine for its role (Gordon reads §1 and §9 first). ⚑ Decision 6's discussion (F3, F9, F12, F15, F16)
has no section in decision 49; its items now go to §2 (carry-over), §9 (local/global, open problems) and the reach
tables; F12 (reach chart) and F15 need a home.

## §10 Formalization

Source: `drafts/method.tex`, `sections/method.tex`. No numbered statements.

| Now | What | Origin | Place |
|---|---|---|---|
| draft "What Lean proves, and what is only computed" | statements as stated vs certificate form; the two search labels | ours (F21) | main |
| draft "How a case is certified" + one tiny worked certificate | case file, test, kernel check | ours (decision 20) | main |
| draft "From the database to the statements" | the 18,983 generated statements match the database keys | ours (decision 20) | main |
| draft "Size of the check" | build statistics | ours (F23) | main |
| draft "What the check caught" | tool errors Lean caught (R57, R60, R63) | ours (F22, decision 24) | main, 1–2 sentences |
| draft "Reproduction" | tags, database commit e3bf810, archive | ours (decision 20b) | main |
| `sections/method.tex` "Searches" + `tab:tests` | exhaustion, contraction then lift (C103), Baumert's spectral method (C52), orbit searches | ours + Gordon §5, AGZ Alg 1, Baumert | an appendix (`method-notes.md`) ⚑ A, B or a new C |
| AI statement (`sections/ai.tex`) | how the work was done | ours (decision 11) | main, short ⚑ in §10 or after it |

**Length now:** `method.tex` 73 lines ≈ 1.5 pp; the draft 106 lines ≈ 2 pp. **New:** **≈ 2 pp** (+ ≈ 1 p of searches in
an appendix).
**Balance:** fine ("Lean is the guarantee, not the topic").

## Appendix B Special criteria, by family

Every row is listed in its family block above; this is the order and the size.

| B.x | Family | Items (current labels) | Settled | Lines now (≈ pp) |
|---|---|---|---|---|
| B.1 | Counting (§3) | `thm:planar` + `rem:planar`, `thm:pdsconverse` + `rem:pdsconverse`, `cor:fullweight`, `prop:exp27`, `thm:twotorsion`, C106 | 3 + 6 + 1 + 4 + 2 | ≈ 130 (1.9) |
| B.2 | Characters and self-conjugacy (§4) | `prop:marked`, `ex:n464`, `rem:defect`, `thm:defect`, `thm:block`, `prop:blockB`, `prop:blockM`, `prop:blockZ`, `prop:blockquot`, `thm:rulee`, `thm:edge`, `cor:edgeblocks`, `rem:sc2`, C63 sentence | 237 + 1 + 77 + 26 + 25 + 45 + 13 + 2 | ≈ 245 (3.6) |
| B.3 | A prime dividing n once (§5) | `prop:modqsplit` | 90 | ≈ 27 (0.4) |
| B.4 | Field descent and multipliers (§6) | `thm:confinement`, `prop:levels`, `thm:intchannel`, `prop:fibreres`, `prop:crosslink`, `prop:orbitfibres`, `thm:periodpair` | 32 + 3 + 3 + 117 + 350 + 10 | ≈ 185 (2.7) |
| B.5 | Lines and channels (§7) | `thm:lineblocks`, `thm:z3z3`, `prop:ownership`, `prop:ruleD`, `thm:signedam` + `rem:arasuma`, `thm:dichotomy`, `prop:ruleT`, the five joins, `prop:twoadic`, `prop:spike` | 75 + 14 + 8 + 7 + 6 + 6 + 52 + 79 + 48 + 11 | ≈ 335 (4.9) |

43 of the 113 current numbered items go to B (32 already there, 11 moved from §3 of the paper), plus C106 and the C63
sentence. **Length:** ≈ 930 lines ≈ **13.5–14 pp** (now 731 lines ≈ 11 pp). **Balance:** B is the paper's
longest part; B.5 alone is ≈ 5 pp. ⚑ The order inside each B.x should follow the main section's order; the opening of
B says what qualifies (a certificate template, a per-case hypothesis, a narrow family or a single case).

⚑ Overview table (`overview.py`): one reach table per family section (its main rows, plus its B rows in a lower block)
replaces the single 2-page `tab:overview`; criteria moved to B with no reach test (full weight, block, signed Arasu–Ma,
dichotomy) keep their Settled count there. Needs `lean_ok` to search `technical.tex` too (`sec3-structure.md`).

---

## (i) Every current numbered item exactly once

Extracted from the `\begin{…}` environments of `sections/*.tex` (theorem, lemma, proposition, corollary, example,
remark; no definitions exist). **113 items** (intro 1, prelim 24, results 52, constructions 3, tables 1, technical 32;
method, open, appendix 0), plus **2 new in the drafts** (`rem:doubling`, `rem:skewpds`; the drafts' `ex:pds`,
`thm:rdsminus`, `thm:rdscomb` are the same labels) = **115**.

| New § | Items (current labels) | n | main / B |
|---|---|---|---|
| §1 | `thm:main` | 1 | 1 / 0 |
| §2 | `lem:square`, `lem:translate`, `lem:contraction`, `thm:pds`, `rem:pds`, `rem:carryover` | 6 | 6 / 0 |
| §3 | `thm:parity`, `rem:parity`, `ex:parity`, `thm:complement`, `ex:complement`; B: `thm:planar`, `rem:planar`, `thm:pdsconverse`, `rem:pdsconverse`, `cor:fullweight`, `thm:twotorsion`, `prop:exp27` | 12 | 5 / 7 |
| §4 | `thm:turyn`, `prop:box`, `thm:selfconjvalue`, `rem:selfconjvalue`, `thm:descent`, `rem:descent`, `thm:rigid`, `thm:ma`, `rem:ma-general`, `rem:ma-cyclic`, `cor:macomb`, `thm:halving`, `rem:halving`, `ex:halving`, `cor:mod8`, `prop:divided`, `thm:smallexp`, `rem:smallexp`, `thm:sylow`, `ex:sylow`, `thm:cube`, `ex:cube`; B: `prop:marked`, `ex:n464`, `rem:defect`, `thm:defect`, `thm:block`, `prop:blockB`, `prop:blockM`, `prop:blockZ`, `prop:blockquot`, `thm:rulee`, `thm:edge`, `cor:edgeblocks`, `rem:sc2` | 35 | 22 / 13 |
| §5 | `thm:modq`, `thm:wilbrink`, `thm:slice`, `cor:ruleP`, `ex:ruleP`, `cor:ruleW`, `thm:ruleR`, `ex:ruleR`, `rem:sliceh`; B: `prop:modqsplit` | 10 | 9 / 1 |
| §6 | `thm:fbound`, `thm:unram`, `thm:kronecker`, `thm:inertia`, `ex:inertia`, `rem:leungschmidt`, `thm:mcfarland`, `rem:mcfarland`, `thm:exempt`, `rem:exempt`, `thm:partial`, `rem:partial`, `lem:pointmass`, `thm:defectmult`, `thm:ramified`, `rem:ramified`, `prop:ruleq`; B: `thm:confinement`, `prop:levels`, `thm:intchannel`, `prop:fibreres`, `prop:crosslink`, `prop:orbitfibres`, `thm:periodpair` | 24 | 17 / 7 |
| §7 | `thm:ils`, `rem:ils`, `thm:tomosq`, `ex:tomosq`, `thm:tan`, `rem:tan`; B: `thm:signedam`, `rem:arasuma`, `thm:dichotomy`, `thm:lineblocks`, `thm:z3z3`, `prop:ownership`, `prop:ruleD`, `prop:ruleT`, `prop:join2`, `prop:join4`, `prop:join8`, `prop:halvedjoin`, `prop:oddfibre`, `prop:twoadic`, `prop:spike` | 21 | 6 / 15 |
| §8 | `ex:pds`, `thm:rdsminus`, `thm:rdscomb`, `rem:doubling`, `rem:skewpds` | 5 | 5 / 0 |
| §9 | `thm:cw195` | 1 | 1 / 0 |
| **total** | | **115** | **72 / 43** |

Checked: each label appears once in this list and once in the family blocks; 1 + 6 + 12 + 35 + 10 + 24 + 21 + 5 + 1 = 115.
Of the 113 current items, 43 go to B: the 32 of `technical.tex` and 11 from the present §3 (`thm:planar`,
`rem:planar`, `thm:pdsconverse`, `rem:pdsconverse`, `cor:fullweight`, `thm:confinement`, `rem:defect`, `thm:block`,
`thm:signedam`, `rem:arasuma`, `thm:dichotomy`).

**New numbered items from the record** (not in the count above): C33 (Proposition, §4), C104 + C105 (one Proposition,
§3), C106 (Proposition, B.1), C108 (one or two Examples, §6), C109 (Example, §6), the signed Johnsen gcd m ∣ gcd(v, s)
(Remark proved on paper, §6), C111 (Remark, §9), C107 (Result, §9), the contracted multiplier theorem (Result, §6, if
numbered), C23 (sentence or Corollary, §4), the transfer theorem (§8, pending). That is **10 to 12 new numbered
items**; the paper goes from 115 to about 125–127.

## (ii) Items not placed or placed with doubt

- **C63** (the Ma tower as value lists, 2 cases, Z64): no statement names it; which Lean name is its own
  (`DividedDemands.false_of_anyCountsMag`? `IsSDS.false_of_maDividedRes`?) is unchecked. Proposed: a sentence under
  `prop:divided` in B.2.
- **C66** (Fix(t) congruences, 89 rows): inside `prop:crosslink`'s settled count (Z55 = 117), no statement of its own.
- **C45** (the Z2-twist, 2 rows): counted with `thm:tomosq` (Z45 = 17) and cited under `thm:turyn`; no statement. Fine as is.
- **C52** Baumert's spectral method and **C103** contraction then lift: methods, placed in §10 / the searches appendix;
  their 11 and 14 cases are in the census.
- **C95** (Wilbrink on an odd quotient, settles no open case): one sentence under `thm:wilbrink`.
- **C12** (the NL family): §9's open question, not a statement.
- **C6** (superseded): not placed.
- **The transfer theorem** (F17) and **the doubling theorem** (decision 29): status of their Lean proofs unknown to me;
  placed as "Theorem if it lands, else Remark / sentence".
- **Counts not settled here:** `prop:exp27` (1 case, no Z of its own); `thm:exempt`'s Z31 / Z51 split; Z105–Z109
  (13 cases, decision 36) are in `overview.tex` for rigid images but missing from `tables.tex`.
- **Credit still open:** C106 (R96 "to be confirmed by the refuter"; C33, C104, C105 settled by R111: Pott credit
  dropped), the transfer theorem's (b) and (c)(i) until Hagita–Schmidt 2001 is read (R111), C109 and the signed gcd (R110 SURVIVES; literature not exhaustive), `cor:macomb` (R96 moved it to
  known: Result or Corollary?).
- **No home in decision 49's outline:** the discussion of decision 6 (F12 reach chart, F15, parts of F16); `tab:known`;
  `tab:triples`; the searches appendix and `tab:tests`; the AI statement.

## (iii) For the introduction

**New results (ours), by family** (frame: one list):

- §3 Counting: support parity (signed form of Wallis–Whiteman); complement bounds; forced zeros (C104/C105).
- §4 Characters and self-conjugacy: the box bound; rigid images (signed form of AGZ); Ma at its edge, p ∣ λc (C33);
  halving with the mod-8 condition (signed form of Arasu, Schmidt–Smith); the divided contraction; characters of
  exponent 3 and 4 (exponent 2 extends He–Wu); Sylow divisibility; the cube rule (sharp at GF(27), GF(243)).
- §5 A prime dividing n once: the slice lemma; rules P, W and R (R a multiplier theorem where gcd(v, n) = p).
- §6 Field descent and multipliers: unramified descent (stronger than Schmidt for gcd(u, n) = 1); the inertia theorem
  (integer functions, n = p); the point-mass lemma and the Second Multiplier Theorem on G − D; divisibility at a ramified
  prime (Miller's setting); rule Q; the signed Johnsen condition m ∣ gcd(v, s) (proved on paper).
- §7 Lines and channels: tomography at n = p².
- §8 Constructions: R − N for affine RDS (iff q = (n+1)²); four signed RDS combinations; doubling for λ ≠ 0; skew
  Hadamard DS minus a PDS; the transfer theorem (if it lands); 477 sets, 163 new triples.
- §9: no CW(195,100); 19,082 cases decided; the (9,8,−1) remark and C111 are findings, not theorems.
- Appendix B: about 30 special criteria (certificate templates), with their counts.

**Failures** (decision 50; all Lean-checked):

- Hall's First Multiplier Theorem and the multiplier conjecture: (217,112,12) with 2, (343,99,1) with 2 > λ; for λ = 0,
  CW(91,36) with gcd(v, n) = 1 (C108, R109).
- Hall–Menon's Second Multiplier Theorem: (285,213,17) with t = 7, n₁ = 49 (C108, R109).
- Johnsen's theorem on −1 as a multiplier: m ∣ gcd(v, k, λ) and 2^{s₁} ≥ k/λ + 1 fail ((36,11,2), (64,22,6)); 60 / 60 /
  49 / 10 over all sets (C109, R110); its signed replacement m ∣ gcd(v, s) holds (proved on paper).
- Not a failure (decision 50): the (9,8,−1) set and Ma's lemma for non-cyclic Sylow subgroups (§4 remark).

## (iv) Estimated pages

| § | Now (pp) | New (pp) |
|---|---|---|
| 1 Introduction | 1.5 | 4 (main claim, results table by family, the lists, flow table, Fig. 3) |
| 2 Preliminaries | 4.5 | 4–4.5 |
| 3 Counting conditions | (in §3 now) | 2 |
| 4 Characters and self-conjugacy | (in §2, §3 now) | 6.5 (split: 4.3 + 2.1) |
| 5 A prime dividing n once | (in §3) | 2.5 |
| 6 Field descent and multipliers | (in §2, §3) | 5.5 |
| 7 Lines and channels | (in §3) | 2.3 |
| 8 Constructions | 2 (draft 4.5) | 4 |
| 9 Census and open cases | 2.8 (draft 3.5) | 6 |
| 10 Formalization | 1.5 (draft 2) | 2 |
| References | 2.5 | 3 |
| A Lean map | 2.5 | 3 |
| B Special criteria | 11 | 13.5–14 |
| searches appendix, `tab:triples` | — | 3 ⚑ |
| **total** | 46 | **≈ 62–64** (body §1–§10 ≈ 39) |

Now §2 + present §3 of the paper = 4.5 + 18 pp; they become §2–§7 = ≈ 23 pp, about the same, as B absorbs the 11
moved items and the reach table splits by family. The growth (≈ +16 pp) comes from the drafts (§8, §9, §10), the
introduction, the failures and B.

