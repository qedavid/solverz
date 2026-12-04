# C3 log: the new §4 (Characters and self-conjugacy), 2026-11-30

Agent's progress notes; the researcher commits.

## Read
frame.md (all), c1-log, c2-log, preliminaries.tex, counting.tex, moved-from-s2.tex, moved-to-appB.tex, results.tex (all),
placement.md (§4 block), R110 (C110, wording), R111 (target 1), claims C23, C33, C63, C110, `General/Ma.lean`,
`Tests/MaNonCyclic.lean`, `CompositeModulus.lean`, build/reach-s4.tex, appendix.py, overview.py.

## Done
- `sections/characters.tex` (new): `\section{Characters and self-conjugacy}\label{sec:family4}`, input in `main.tex` after §3
  (the two table-of-contents lines after `\maketitle` are kept). Assembled by a script from line ranges of the old files, so
  statements and proofs are verbatim unless listed below. Opening (idea, what is ours, standing notation, pointer to
  `tab:reach-s4`), then
  - 4.1 Turyn's congruence (`sec:turyn`): `thm:turyn` (Result), the C23 sentence, the box bound (`prop:box`), character
    values and descent (`thm:selfconjvalue` + `rem:selfconjvalue`, `thm:descent` + `rem:descent`, Results), rigid images
    (`thm:rigid`);
  - 4.2 Ma's lemma (`sec:ma`): `thm:ma` (Result) + `rem:ma-general`, `prop:maedge` (new), `ex:ma-noncyclic` and
    `rem:ma-noncyclic` (new, replace `rem:ma-cyclic`), `cor:macomb` (Result), halving (`thm:halving`, `rem:halving`,
    `ex:halving`, `cor:mod8`), the divided contraction (`prop:divided`);
  - 4.3 Characters of p-group quotients (`sec:pgroup`): `eq:inversion`, `thm:smallexp` + `rem:smallexp`, `thm:sylow` +
    `ex:sylow`, `thm:cube` + `ex:cube`;
  - the close: an unnumbered paragraph naming the Appendix B criteria, `\input{build/reach-s4}`.
- `sections/results.tex`: the subsections "Characters of p-group quotients" and "Self-conjugacy and Ma's lemma" removed
  (labels `sec:res-pgroup`, `sec:res-ma` dropped; nothing in the built paper refers to them). It keeps its opening, the old
  overview table and the subsections for §5–§7 (slice, field descent, multipliers, lines, channels); it is now §5.
- `sections/moved-from-s2.tex`: `thm:turyn`, `thm:ma`, `rem:ma-general`, `rem:ma-cyclic`, `thm:selfconjvalue`,
  `rem:selfconjvalue`, `thm:descent`, `rem:descent` and the divided-contraction sentence removed. Left: Table known,
  `thm:modq`, the multiplier, field descent and Wilbrink blocks (C4, C5).
- `sections/moved-to-appB.tex`: new block "Characters and self-conjugacy: special criteria": the old subsubsection "Coset
  types and blocks" verbatim (`rem:defect`, `thm:block` with proof, their connecting paragraphs), and one new sentence for
  C63 (the Ma tower; Lean `MaTowerCert.not_hasSDS`, confirmed in `MaTower.lean:680` and C63.md; 2 cases, `\zrows{Z64}`).
  `prop:marked`, `ex:n464`, `thm:edge`, `cor:edgeblocks`, `thm:rulee`, `thm:defect`, `prop:blockB/M/Z/quot`, `rem:sc2`
  were in `technical.tex` already and stay there.
- Reference words: "Theorem~\ref" → "Result~\ref" for `thm:turyn`, `thm:ma`, `thm:selfconjvalue`, `thm:descent` and
  "Corollary" → "Result" for `cor:macomb` in characters, results, moved-to-appB, technical (20 places in technical and
  tables, some inside statements of Appendix B: reference word only), method, preliminaries. §2.4 now points to
  `ex:ma-noncyclic` and `rem:ma-noncyclic`. `tables.tex` row "Ma's lemma; … at its edge" cites `prop:maedge` too.
  `technical.tex` opening names `sec:family4`.
- `appendix.py`: SECTIONS has `characters`; CLOSER `thm:ma` = `General.ma_dvd_contract_sub`, `General.ma_le`,
  `Ma.dvd_contract_sub`, `maRule`; new `prop:maedge` = `General.ma_dvd_lam_mul`, `IsSDS.dvd_lam_mul_of_ma`; new
  `ex:ma-noncyclic` = `Tests.sds981_isSDS`, `Tests.MaNonCyclic.sds981_ma_noncyclic_fails`, `…sds981_not_modEq_on_coset`,
  `…sds981_chi`. 83 statements (81 + 2).
- `overview.py`: RESULTS has the five labels printed as Results; LEAN_TEXT, LABEL_TEXT have `characters`; `prop:maedge`
  removed from PLANNED; the row "Ma at its edge" takes its Lean name from its own label (no `lean_label`, `claims`).

## Statements: text old → new
| Label | Lean | Old | New |
|---|---|---|---|
| `thm:ma` | `General.ma_dvd_contract_sub`, `General.ma_le` (`Ma.dvd_contract_sub`, `maRule`) | Theorem; "… Hence p^b ≤ 2c if n ≠ 0, and p ∣ λc if b ≥ 1 and H ≠ Z_p." | Result, same heading; "… Hence p^b ≤ 2c if n ≠ 0." |
| `prop:maedge` (new) | `General.ma_dvd_lam_mul`, `IsSDS.dvd_lam_mul_of_ma` | the last clause of `thm:ma` | Proposition (Ma at its edge): "Under the hypotheses of Result ma let b ≥ 1 and H ≠ Z_p. Then p ∣ λc." With a proof (C33's: p divides the contraction to H/P; its autocorrelation at g ≠ 0 is λpc) |
| `ex:ma-noncyclic` (new) | `Tests.sds981_isSDS`, `Tests.MaNonCyclic.sds981_chi`, `…sds981_ma_noncyclic_fails`, `…sds981_not_modEq_on_coset` | part of `rem:ma-cyclic` | Example: the set, χ(D) = ±3ω^i, for every u ≠ 0 some h with D(h+u) ≢ D(h) mod 3, every coset of each P carries two values not congruent mod 3 |
| `rem:ma-noncyclic` (new) | — | `rem:ma-cyclic`: "cannot be dropped", "do not apply" | Remark in R110's wording: only the single-subgroup form fails; the 441 (computed, not checked in Lean); Ma–Schmidt's form with the decomposition (proved on paper); open for SDS |
| `thm:turyn`, `thm:selfconjvalue`, `thm:descent` | unchanged | Theorem | Result, same heading and text |
| `cor:macomb` | `maCombRule` | Corollary (Ma's lemma with self-conjugate moduli), with a proof environment | Result (Ma's lemma with self-conjugate moduli; Turyn, Thm. 6, Lemma 5), same text; the proof follows as a paragraph ("Indeed, …") |
| `thm:rigid` | unchanged | heading "(rigidity)" | heading "(rigidity; signed form of the rigid image for λ = 0, cf. the remark after [agz, Thm. 2.2] and [tan, Thms. 4.6, 4.10])"; same text |
| `thm:halving` | unchanged | heading "(halving; for weighing matrices: Arasu …; Schmidt and Smith …; Tan …)" | heading "(halving; signed form of the splitting of a circulant weighing matrix, cf. …)", same sources; same text |
| `thm:smallexp` | unchanged | no heading | heading "(quotients of exponent 2, 4 and 3)"; same text |
| `cor:mod8` | unchanged | proof cites `prop:divided` | same statement; proof self-contained (Z = ā/2 from Result ma and the contraction lemma), because it now stands before `prop:divided` (frame's order) |

Lean re-read for the split: `General/Ma.lean` (`ma_dvd_contract_sub`, `ma_le`, `ma_dvd_lam_mul`). H ≠ Z_p is "ZMod (p^J) × K
has an element ≠ 0"; b ≥ 1 is `0 < b`; `ma_dvd_lam_mul` has no n ≠ 0, as printed.

## New prose and what it rests on
- C23 sentence (after `thm:turyn`): CRT over several self-conjugate primes "as in Turyn's work [Lemma 3, Thm. 6]"; Lean
  proves the box test with the composite q (`not_hasSDS_of_compositeModulus`, checked: `BoxOk` with `modulusProd L`); "the
  combination with the box is ours"; `\zrows{Z22}`. C23.md also names Leung–Schmidt Result 2.5; left out, because
  `thm:kronecker` cites the same number for Arasu–Ma's lemma: check which is right.
- After `thm:ma`: "for a difference set the bound is p^b ≤ c" (as §2.4); the Lean sentence now names `General.ma_le` too.
- `prop:maedge` credit (R111): ours; Ma's lemma plus "the G/P step of [flss]" (no theorem number: unverified in the journal
  version); the corollary for a cyclic Sylow p-subgroup of order ≥ p² as an unnumbered sentence (R111 1a). R111's sentence
  "for difference sets the hypotheses cannot hold" is not printed: it is clear only for c = 1; printed is "there the
  coefficients 0 and 1 force D = PZ, which is impossible".
- `rem:ma-noncyclic`: decomposition rechecked by a script; "the example contradicts no published theorem" (R110 F2.3).
- `thm:rigid` credit paragraph: added "the form for every λ is ours" (placement.md, C54).
- 4.3 opening: "The three theorems are ours in the form stated; the classical results they extend are named after each"
  (the three credit paragraphs, unchanged).
- Close: the Appendix B criteria by label; the Ma tower without a label.

## Not as frame.md says, or open
- Length: §4 is pp. 8–16 of build/main.pdf, about 7 pp of text plus the table (frame: ≈ 6.5 pp).
- The C63 sentence is unnumbered text in the holding file; the reach table's row "The Ma tower" still cites `prop:divided`.
- FLSS theorem number not printed (open credit point).
- `thm:block` and `rem:defect` moved to the holding file, not into `technical.tex` (C10 places them).
- The Examples `ex:halving`, `ex:cube` still say "no criterion of Table~\ref{tab:reach}" (the old overview table in
  `results.tex`, which also still lists the §4 criteria); retarget when the old table goes (C6), as in C2.
- `results.tex` (now §5) keeps its old title and opening ("This section proves the criteria …") until C4–C6.
- Drafts not touched: `drafts/open.tex` (58–132) says "Theorem~\ref{thm:turyn}", "Theorem~\ref{thm:ma}",
  `Section~\ref{sec:res-ma}`; `drafts/method.tex` (68) "Theorem~\ref{thm:turyn}": change when merged (C8, C9).
- `claims/C110.md` and `_claims.md` still title C110 "Ma's lemma needs a cyclic Sylow subgroup; it fails": not edited
  (outside papers/).

## Build
`python appendix.py`: 83 statements, 12 cite General/. `python overview.py`: 27 criteria, 23 known results, 68 rows in 5
reach tables. `latexmk`: exit 0, 52 pages (48 before; the new table of contents accounts for part), no LaTeX warnings, no
undefined references, 38 box notices as before. §4 is pp. 8–16 (4.1 p. 8, 4.2 p. 10, 4.3 p. 12, table pp. 15–16);
statements 4.1–4.24. Pages rendered to build/c3/p-08…16.png and read.
