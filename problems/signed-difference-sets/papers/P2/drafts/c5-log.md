# C5 log: the new §6 (Field descent and multipliers), 2026-11-30

Agent's progress notes; the researcher commits.

## Read
frame.md (all), c1- to c4-log, preliminaries.tex (§2.4), characters.tex, primeonce.tex (style), results.tex (all),
moved-from-s2.tex, moved-to-appB.tex, technical.tex (B "Multipliers", "Field descent"), drafts/constructions.tex ("−1 as a
multiplier", "The multiplier conjecture fails"), constructions-existence.patch, constructions-notes.md, placement.md (§6,
§3 blocks), build/reach-s6.tex, R109 (all), R110 (C109), R111 (target 2), R117 (§2), claims C104–C106, C108, C109, C10, C16,
Lean: `Multipliers/{Basic,N11602,N21455,N31752,CW91,Johnsen,JohnsenSigned}.lean`, `General/RamifiedTwo.lean`,
`MultiplierWitt.lean` (C9, C10), `IndexQ.lean`, `IndexQSign.lean`, `IndexQSplit.lean`, `IndexQRows/Part02.lean`,
`IndexQSignRows/Part01.lean`. All are imported in the root.

## Done
- `sections/descent.tex` (new): `\section{Field descent and multipliers}\label{sec:family6}`, input in `main.tex` after §5.
  Assembled by `build/c5/assemble.py` from line ranges of the old files (statements and proofs verbatim unless listed
  below) and the new prose of `build/c5/new/` (`build/c5/newtext.py` writes most of it); `build/c5/edit.py` does the edits
  outside it. Opening (idea, what survives and fails, what is ours, pointer to `tab:reach-s6`), then
  - 6.1 Field descent (`sec:fielddescent`): idea paragraph; `thm:fbound` (Result); `thm:unram` with proof and its paragraph;
    `thm:kronecker` (Result); `thm:inertia` with proof and credit paragraph, `ex:inertia`; `rem:leungschmidt` (two
    sentences);
  - 6.2 Multipliers (`sec:multipliers`): idea paragraph (the two steps of a multiplier theorem; survives, fails, repaired);
    *What survives*: `thm:mcfarland` (Result), `rem:mcfarland`, `thm:contracted` (Result, new number), `thm:exempt`
    (Result), `rem:exempt`, `thm:partial` (Result), `rem:partial`;
    *What fails*: the three classical statements with their sources, `ex:fmt`, `ex:smt`, `ex:multconj`, the credit
    paragraph, the counts over our sets with `tab:nonmult` (guarded, see below);
    *The multiplier −1*: Johnsen's four results, `ex:johnsen`, the counts (guarded), `prop:johnsensigned` with proof and
    credit;
    *The repair*: lead-in, `lem:pointmass`, `thm:defectmult`, one sentence on `ex:smt`, `thm:ramified`, `rem:ramified`;
  - 6.3 Orbit counting (`sec:orbits`): `prop:ruleq` with proof and credit; `prop:forced` with proof, its use, an instance
    on Z₄₇₅, the credit paragraph;
  - the close: an unnumbered paragraph naming the Appendix B criteria, `\input{build/reach-s6}`.
- `sections/results.tex`: the subsections "Field descent" and "Multipliers" removed (labels `sec:res-descent`,
  `sec:res-multipliers` dropped). It keeps its opening, the old overview table and the §7 subsections; it is now §7.
- `sections/moved-from-s2.tex`: the multiplier and field-descent blocks removed. Left: Table known and the Baumert
  sentence (C52; to §9).
- `sections/moved-to-appB.tex`: new block "Field descent and multipliers: special criteria": the full statement of
  Leung and Schmidt's theorems (the old `rem:leungschmidt`, verbatim, relabelled `rem:leungschmidtAB`), `eq:pcount` with
  its paragraph, `thm:confinement` with proof and its paragraph (verbatim; its pointer to the remark retargeted), and the
  new `prop:splitsearch` (C106). `prop:levels`, `thm:intchannel`, `prop:fibreres`, `prop:crosslink`, `prop:orbitfibres`,
  `thm:periodpair` were in `technical.tex` already and stay there.
- Reference words "Theorem" → "Result" for `thm:mcfarland`, `thm:exempt`, `thm:kronecker`, `thm:partial`, `thm:fbound`
  (preliminaries 3 + 2 plural forms, primeonce 6, technical 14 + 1 plural, characters 1, open 1, results 4, moved-to-appB 1,
  method 4 table/plural forms, tables 5 rows; some inside statements of Appendix B and of §5, §7: reference word only).
  `tables.tex`: the row "Coset search on a quotient; self-conjugate exemption" now cites `thm:contracted` in place of
  `thm:mcfarland`. §2.4's pointer `sec:res-multipliers` → `sec:multipliers` with Examples `ex:fmt`–`ex:johnsen` (the
  `% C5` comment removed). `technical.tex`: opening names `sec:family6`; "Theorem B of Remark" → `rem:leungschmidtAB`.
- `refs.bib`: `ang-ma05` (as given), `mcfarland-ma90` (McFarland, Ma, Arch. Math. 54 (1990) 610–623: from memory and the
  note in `scratch/johnsen-lit/notes.md`, not opened: check), `arasu-ma-jspi01` (Arasu, Ma, JSPI 95 (2001), no pages: the
  paper R111 names as the source of "Thm 2"; not opened by R111 either). `johnsen64`, `hall-ryser51`, `arasu-seberry`
  were there.
- `appendix.py`: SECTIONS has `descent`; CLOSER has `thm:contracted`, `ex:fmt`, `ex:smt`, `ex:multconj`, `ex:johnsen`,
  `prop:johnsensigned`, `prop:forced`, `prop:splitsearch`; `thm:ramified` also lists the two `General.…_ramified` names
  of `rem:ramified` (a Remark has no row of its own); the four Examples and `prop:johnsensigned` are in REPLACED (only
  their own names print). 91 statements (83 + 8).
- `overview.py`: RESULTS has the six §6 Results; LEAN_TEXT, LABEL_TEXT have `descent`; `prop:forced`, `thm:contracted`,
  `prop:splitsearch` removed from PLANNED; the row "Split search" moved from family 3 (appendix block) to family 6
  (appendix block, last); the old Table known's "contracted form" row cites `thm:contracted`; the four `fails` items
  carry their Example labels.

## Statements: text old → new
| Label | Lean | Old | New |
|---|---|---|---|
| `thm:fbound`, `thm:kronecker`, `thm:mcfarland`, `thm:exempt`, `thm:partial` | unchanged | Theorem | Result, same heading and text |
| `thm:contracted` (new number) | `IsSDS.exists_translate_fixed_contract'` (C10; C16: `IsSDS.exists_translate_fixed_contract`) | unnumbered paragraph "The same holds for the coset sums on a quotient H with gcd(\|H\|, n) = 1: a translate is fixed by every t prime to \|H\| with t ≡ p^{f_p} (mod exp H) for every prime p ∣ n. This is the contracted multiplier theorem [Lander 5.6], used for weighing matrices in [AGZ 4.1]." | Result (the contracted multiplier theorem; Lander Thm 5.6; for weighing matrices AGZ Thm 4.1): "Let a be the contraction of a signed difference set to a quotient H with n ≠ 0 and gcd(\|H\|, n) = 1. Then some translate of a is fixed by every integer t prime to \|H\| with t ≡ p^{f_p} (mod exp H) for every prime p ∣ n." (n ≠ 0 is Lean's `hn0`; one translate for all t, as Lean) |
| `prop:johnsensigned` (new) | `IsSDS.dvd_card_mul_sub_sum`, `IsSDS.dvd_card_and_dvd_sum` | — (frame: a Remark proved on paper) | Proposition: n = m², m ≥ 0 an integer; for some g, D(x) = D(−x − g) for all x or D(x) = −D(−x − g) for all x ⇒ m ∣ v·D(x) − s for every x; if 0 < k < v, m ∣ v and m ∣ s. (s = Σ D as §2.1 defines it; Lean's `m : ℕ`, `hk0`, `hkv`.) With a proof (the module doc's) |
| `prop:forced` (new) | `IndexQ.two_mul_le_forced`, `IndexQ.two_mul_le_forced_minus`; rows `IndexQ.not_hasSDS_of_forcedRow`, `…forcedSignRow` | — (C104, C105 were not in the paper) | Proposition: D fixed by x ↦ tx for all t in a finite set T, p₀ ≠ 0, F = #{x : tx ≠ x + p₀ for every t ∈ T} ⇒ 2n ≤ 4F and 2n ≤ F + 3(k − s). With a proof. The row forms (McFarland's translate, −D when s < 0) are prose after it |
| `prop:splitsearch` (new, App. B holding file) | `IndexQSplit.autocorr_split`, `abs_shiftDiff_le`, `shiftDiff_nsmul`, `false_of_splitCheck`; `IndexQRows.not_hasSDS_z140` | — (C106 was not in the paper) | Proposition: p ≠ 0, 2p = 0, w = D − D(· + p), ψ: L × K → G injective, p ∉ im ψ, every x has D(x + p) = D(x) or lies in im ψ ∪ (im ψ + p), t with D(tx) = D(x), tp = p, t = 1 on K ⇒ W = w∘ψ has \|W\| ≤ 2, W(tz) = W(z), autocorrelation n[h = 0]; if no such W exists, D does not. Lean's `autocorr_split` has a general H and no p ≠ 0 (it follows from p ∉ im ψ); the search is `false_of_splitCheck` |
| `ex:fmt`, `ex:smt`, `ex:multconj`, `ex:johnsen` (new) | C108's and C109's names (`Multipliers.*`), listed in the text and in Appendix A | paragraphs of `drafts/constructions.tex` | Examples; each fact carries its Lean name |
| `rem:leungschmidt` | — | 25 lines (Theorems A and B restated) | two sentences; the full text is `rem:leungschmidtAB` in the holding file |
| `rem:ramified` | `General.pow_mul_pow_dvd_cross_ram`, `General.exists_fixed_of_ramified` | "[proved on paper] The same argument at a second prime r ≠ q with r ∤ v, r^e ∣ n′ and t ≡ r^{f′} (mod exp G) gives r^e ∣ W, so that Lemma pointmass applies with n₁ = q^{E−1}r^e; replacing D by −D, the condition is n₁ > v + λ − 2\|s\|. For difference sets Miller's condition … Lean has the divisibility at r only inside the case certificates." | heading "a second prime"; under the hypotheses of Theorem ramified on a, r a prime, r ∤ \|G\|, r^e ∣ n′, t ≡ r^{f′} (mod exp G): q^{E−1}r^e divides every coefficient of a^{(t)}a^{(−1)} − μG (first name); for a signed difference set with q^{E−1}r^e > v + λ − 2\|s\|, t is a multiplier and a translate is fixed (second name). Miller's sentence kept; the "only inside the case certificates" sentence dropped |
| `thm:unram`, `thm:inertia`, `lem:pointmass`, `thm:defectmult`, `thm:ramified`, `prop:ruleq`, `thm:confinement` | unchanged | — | verbatim. Reference words inside proofs and paragraphs: `thm:unram`'s proof "By the contracted form of Theorem mcfarland" → "By Result contracted"; "Schmidt's bound (Theorem fbound)" → Result; `thm:inertia`'s proof "as in Theorem kronecker" → Result; `rem:partial` "In Theorem partial" → Result; after `thm:defectmult` "Unlike Theorem mcfarland" → Result |

## New prose and what it rests on
- Opening and the idea paragraph of 6.2: σ_t fixing the primes above n makes χ(D) and χ(D^{(t)}) associates, Kronecker;
  the two steps of a multiplier theorem are §2.4's; "for n₁ = n and gcd(v, n) = 1 the second step is a character argument
  too" (W/n has integer coefficients and character values of absolute value 1).
- 6.1 idea paragraph: the old one without the confinement clause. Counts: `\zrows{Z36}` after `thm:fbound`, `\zrows{Z75}`
  after `thm:kronecker` ("with a search over the coset sums that t fixes": Z75's record).
- Counts in 6.2: McFarland `Z15 + Z27 + Z108`, contracted `Z28 + Z51`, exempt `Z31`, partial `Z52` (as the reach table
  groups them).
- *What fails*: the statements of the First and Second Multiplier Theorem and of the conjecture as R109 gives them (Hall–Ryser
  1951 Thm 3.1 and Lander Thm 5.3 as instructed; neither opened by me). R109's corrections applied: the Second Multiplier
  Theorem has its own Example; "In this example gcd(v, n) = 49" and "We have no set with λ ≠ 0 and gcd(v, n) = 1 on which
  the First Multiplier Theorem fails"; "McFarland's theorem survives" (no "only"), with the remark that 2, 5, 7 are not
  McFarland multipliers in the two examples (R109 F2: M = {1} for N11602; 2, 7 ∉ M for N21455). CW(91,36) credited to
  Arasu–Seberry Cor. 1; "that 2 and 3 are not multipliers of it, and the examples with λ ≠ 0, we did not find in print".
- Johnsen: theorem numbers as R110 checked them; the wording "the condition on the greatest common divisor fails without
  the bound on 2^{s₁} failing" (R110 F1.4). Credit of `prop:johnsensigned` per R117: Johnsen Thm 3.4 for difference sets
  ("see also McFarland and Ma"), Ang–Ma Thm 2.5 (λ = 0, D^{(−1)} = D, 2m ∣ v for m ≥ 2, the same Fourier inversion), the
  general signed form ours. Last sentence: s = ±9 and ±20 for the two sets (s² = k + λ(v − 1)), 3 ∣ gcd(36, 9),
  4 ∣ gcd(64, 20).
- After `thm:defectmult`: the set of `ex:smt` has s² = 71², v − 2·71 + λ = 160 > 49, so it does not meet the theorem's
  size condition (arithmetic; R109 gives s = 71).
- `prop:forced`: the instance (475, 238, 117) on Z₄₇₅ (row N63314, `IndexQSignRows/Part01.lean`: 14 multipliers, all
  ≡ 1 mod 5, shift 95, 95 + 3·2 < 242; 4·95 = 380 ≥ 242, as C105 and R111 say). Credit per R111: Arasu–Ma 2001 (JACO)
  Prop. 2.3 with its hypotheses (odd q, cyclic Sylow q-subgroup of order ≥ q², t ≡ 1 + q^{j−1}, σ_t fixing the primes
  above n), the DS bound "Arasu–Ma 2001 Thm 2" (cited as the JSPI paper) and Miller (proof of Thm 1); the two bounds ours;
  q = 2 not covered by the structure theorem. No Lander or Pott citation.
- `prop:splitsearch`: the Z₁₄₀ application as C106 and `IndexQRows/Part02.lean` give it; credit sentence "the function W
  and its search we did not find in print" (C106; R96's "to be confirmed" is a comment in the file).
- Close: the Appendix B criteria by label, in the words of their own texts.

## C7 must wire up (the existence generator)
- The counts over our sets (`\exMultPop`, `\exMultTests`, `\exMultFail`, `\exMultFailCoprime(List)`, `\exFMTPop`,
  `\exFMTFailList`, `\exMultTwo*`, `\exMultOdd*`, `\exCoprime`, `\exStored`; Johnsen: `\exMinusOne`,
  `\exMinusOneIdentity`, `\exJohnsenParity`, `\exJohnsenGcd`, `\exJohnsenRank`) and `tab:nonmult`
  (`build/existence-nonmult.tex`) come from `existence.py`, which exists only in `drafts/constructions-existence.patch`.
  Their text is in `descent.tex` already (moved from the constructions draft, adapted to R109, R110), inside
  `\ifdefined\exMultPop … \else \todo{…}\fi` and `\ifdefined\exMinusOne … \else \todo{…}\fi`: the PDF prints two TODO
  lines now and the text once `main.tex` inputs `build/existence`.
- To do at C7: add `existence.py` (the patch), run it in `latexmkrc`, `\input{build/existence}` in `main.tex`; refresh
  `data/existence/` (it is the A8 data: 477 sets, 475 stored; the baseline has 481 with Z110), then check the generator's
  assertions (e.g. "all sets with −1 a multiplier meet the parity conditions") on the four new sets; remove the two
  `\ifdefined` guards; remove "The multiplier conjecture fails" and "−1 as a multiplier" from `drafts/constructions.tex`
  (not edited now); the table's caption says "(computed)".
- Tested: `existence.py` extracted from the patch (`build/c5/existence_test.py`) gives 60 / 60 / 49 / 10 and 12 failing
  sets; with `\input{build/existence}` the paper builds without warnings and the guarded text and table print
  (`build/c5/main-with-existence.pdf`, pages `build/c5/test-23.png`, `test-24.png`). The generated files were moved to
  `build/c5/existence-test/`; the delivered build does not use them.

## Not as frame.md says, or open
- The Johnsen counts and `tab:nonmult` are not in the built PDF (above).
- `thm:exempt`, `thm:partial` stand under "What survives", before the failures (the task's order), not after the repair
  (frame's order).
- `rem:leungschmidt`: its full statement went to the holding file as `rem:leungschmidtAB`, because `thm:confinement` and
  `thm:intchannel` (Appendix B) cite "Theorem A/B of Remark …".
- `prop:splitsearch` is a new statement, not a move; its credit is open (R96).
- Length: see Build.
- `thm:kronecker` still cites Leung–Schmidt Result 2.5 (C3's open point: C23 names the same number); not checked.
- `mcfarland-ma90`, `arasu-ma-jspi01`: bibliographic data not checked against the papers; "Thm. 2" of the second is
  R111's reading of Miller.
- `ex:inertia` still says "another criterion of Table~\ref{tab:reach}" (verbatim; the old overview table is in §7 until
  C6). The old overview table and Table known (in `results.tex`, now §7) still list the §6 criteria.
- `results.tex` (§7): "The contracted form of Result mcfarland" (proof of `thm:dichotomy`) could cite `thm:contracted`;
  left for C6 (reference word only changed).
- The header comment of `moved-from-s2.tex` says the labels `sec:multipliers`, `sec:fielddescent` were dropped; §6 uses
  them again.
- §2.4 (last sentence) still says of the (9,8,−1) decomposition "a direct computation, proved on paper", while
  `rem:ma-noncyclic` cites Lean since C4: not touched.
- Drafts not touched: `drafts/open.tex`, `drafts/method.tex`, `drafts/constructions.tex` use "Theorem~\ref{thm:mcfarland}"
  etc.; change when merged.
- frame.md not edited (C5 box, list L entries for the signed Johnsen condition and `rem:ramified`).

## Build
`python appendix.py`: 91 statements, 12 cite General/. `python overview.py`: 27 criteria, 23 known results, 68 rows in 5
reach tables (the split search now in `reach-s6`). `latexmk`: exit 0, 58 pages (53 before), no LaTeX warnings, no undefined
references; 49 box notices (36 before), none from `descent.tex`: the new ones are underfull lines in the ragged cells of
the Appendix A table (eight new rows with long Lean names) and of the tables after it. §6 is pp. 19–26 (opening p. 19,
6.1 p. 20, 6.2 p. 21, 6.3 p. 25, the close and the table p. 26, the table ends on p. 27 top); statements 6.1–6.24; about
6.5 pp of text plus the table (frame: ≈ 5.5 pp), with two TODO lines in place of ≈ 0.4 p of counts and `tab:nonmult`.
Appendix B: `rem:leungschmidtAB` B.8, `thm:confinement` B.9, `prop:splitsearch` B.10 (pp. 46–47). Pages rendered to
`build/c5/p-19…26.png` and read (19, 22, 23, 25, 26; 23–24 also with the existence macros). Scripts: `build/c5/assemble.py`,
`newtext.py`, `edit.py`, `fix*.py` (git-ignored); the files before the step are `build/c5/*.before.*`.
