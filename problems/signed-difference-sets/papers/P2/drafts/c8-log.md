# C8: §9 "Census and open cases" (log)

2026-11-30. Not committed. Build: `latexmk -outdir=build/c8`.

## Start

- Read: frame.md (all), drafts/s9-outline.md, s9-pipeline-log.md, credit-fix-r121-log.md, main.tex, latexmkrc,
  build/{census,sieve,numbers_open,numbers,crosstables,figures}.tex, tab-smallest-open.tex, overview.py, sieve.py,
  census.py, numbers.py, sections/{tables,open,method,moved-from-s2}.tex, drafts/open.tex, figures/sieve.tex.
- State found: `data/census/johnson_certified.tsv` is header only, so `\johnsonCertified` = 0 and the flow ends at
  `\stillOpen` = 3,330 (D3 not yet in the data). The text must read right for 0 and for 232.

## Scripts and data (done before the text)

- `data/census/lists.tsv` (new): the cases §9 names: C112's 7 (R116), Theorem A's 15 (R120), the 3 open twins (D12).
  `data/census/constants.tsv` (new): counts taken from a review or claim (C111: 107, 94, 13, 5, 9, 2; R114: 9 orbits,
  4,240 candidates, 3 programs), each with its source.
- `census.py`: reads both; checks every listed case is open here, C112's list = the open cases with n = 196 on [7,49],
  the twins = the open (243,177,96) cases. New macros: `\ifJohnsonCertified{yes}{no}`, `\openVmax`, `\openNoPairGroups`
  (274, recomputes C111's stale count on today's open set), `\sevenFortyNine*`, `\theoremA*`, `\twins*` (Cases,
  JohnsonReplay, JohnsonClaim, JohnsonLean, UnionOpen), the constants, `\gokanakondaTuryn/Box/Parity/Complement`,
  `\gokanakondaCertOurs`, `\masselotHeWu`, `\masselotOther`. Table tab:smallest: a stopped search is now N too (was "--"),
  as §9.2 labels it.
- `overview.py`: writes `build/reach.tex` (Table tab:reach, combined, with the Credited column from data/sieve.tsv) instead
  of the five `build/reach-s<n>.tex`; new rows: Baumert (in §6, where the sieve counts it), three direct-search rows
  (App. C), four construction rows (§8). Each family's Credited total is asserted equal to the sieve's.
  Found: the Z2-twist (2 cases, TwistSelfConjRows) has its certificate in the Turyn row (§4) but the sieve counts it in §7
  with thm:tomosq; the table credits it there (`SIEVE_ROW`).
- `data/crosstables/crosstables.py`: `\xt{t4.vmax}`, `\xt{t4.rs.hitsLarge}`, `\xt{all.pyOnly}`, `\xt{all.py.turyn}`.

## Text and wiring

- `sections/census.tex` (new, §9; labels `sec:census`, alias `sec:tables`; 9.2 keeps `sec:open`, so §1's references still
  resolve until C11). `sections/tables.tex` and `sections/open.tex` deleted from the working tree (replaced; not staged).
- `sections/reach.tex` (new): Appendix D, `app:reach`, inputs `build/reach.tex` (D1).
- `main.tex`: order constructions, moved-from-s2 (holding), census (§9), method (§10 at C9), ai; appendix D after data.
- `latexmkrc`: overview.py after sieve.py (it reads data/sieve.tsv).
- §3–§7 (mechanical, `scratch/c8/retarget.py`): the 5 `\input{build/reach-s<n>}` removed; 20 `tab:reach-s<n>` references
  (15 places) now `Table~\ref{tab:reach}` ("in Appendix~\ref{app:reach}" in the openings; "and, below them," in the
  closing paragraphs). No other change in those sections.
- `sections/moved-from-s2.tex`: the Baumert sentence moved to §9 (how to attack a case).
- `refs.bib`: `lms10`, `gordon-ds-db`, `gordon-cw-db` added. `gordon` (Gordon, Signed difference sets, DCC 91 (2023),
  arXiv:2212.10630) was there; cited where §9 introduces the table. Its pages are not in the entry.
- `appendix.py`: SECTIONS reads census instead of tables; CLOSER gets `res:onezero`. Not rerun (Appendix A is C10's).
- `figures/sieve.tex`: now input by §9 (comment updated).

## Departures from the outline (and why)

- D3: `johnson_certified.tsv` is still empty, so the flow prints 43 elsewhere and 3,330 open. The text is written for
  both states through `\ifJohnsonCertified{..}{..}` and `\johnsonCertified`; nothing in the .tex changes when the file fills.
- Table tab:openclaims merged into one sentence (the best-evidence split, which sums to `\stillOpen`); tab:state is the
  one summary table. Its Lean count for open cases is `\openClaimLean` (Johnson's + 4ndrxxs'), not the outline's 70.
- tab:opentypes: columns Cases, Cyclic, Open in every source, Smallest; the per-type E/N columns are dropped (the draft
  counted stopped searches as N in one table and not in the other); tab:searches has the totals.
- 9.3: no class (ii) "our criteria" count (no partition exists, pipeline log); the text says which exclusions follow
  from published theorems and claims none of the others as new. Halving (R112 F6) is not named: it is a first-program-only
  rule. The RDS(469,...) sentence is left out (D7(e) undecided).
- Open problems: "public proofs for the claimed decisions" left out (D11); "C112 in Lean" and "4ndrxxs' Lean" added.
- The combined reach table is Appendix D (`sections/reach.tex`), after Appendix C.
- He and Wu's count: the text says the count is ours (I6: their repository reports three fewer).
- Baumert's search has its row in §6 of tab:reach (the sieve counts it there), not in the App. C block.

## For the pre-refuter checks

- Bib, unverified: `lms10` (journal data from R114; the preprint was read, not the journal version); `gordon-ds-db`,
  `gordon-cw-db` (titles from the repositories' READMEs / E20's NOTICE; the DS repository's README has no title line);
  `gordon` has no pages.
- Stated in print, source not read by us: Lander's Theorems (not cited); Delsarte–Goethals–Seidel Thm 2.1, §2 (ii) and
  AJMP as R105 gives them; Geramita–Geramita–Seberry Wallis via Wallis–Whiteman §2 (R112 opened it); Arasu–Hollon
  Table 14 "abelian groups of order below 100" (E20's description); Tan Table 4; AGZ Table 10, Thm 4.1; Turyn Thm 6;
  Arasu 1998 Thm 4; BJL Cor. VI.5.13 (via Gordon 2020, R114); LMS Thm 1.3 (R107, R114: preprint). ProofXiv B's Lean
  files were not available to R118 (the table says the Lean of other sources was not compiled).
- Numbers whose source is a review or claim constant (data/census/constants.tsv): C111's 107, 94, 13, 5, 9, 2; R114's
  9 orbits, 4,240 candidates, 3 programs. In crosstables.py: R112's 700, 0, 407, 8. In existence.py (already there):
  nothing new.
- Literal numerals left in the text: dates, version numbers, commit ids, parameters of named cases (corrections,
  (475,241,120), (120,51,2), (243,177,96), CW(155,12), CW(167,12), (416,166,66), (4606,1536,512) and its complement),
  orders in statements (36, 100, 30, 243, 196, 1024), and the two v2.0-recorded corrections named in the D6 sentence
  (if the data change, that naming must be rechecked; the counts are macros).
- Range of the table (5 ≤ v ≤ 883, −1 ≤ λ ≤ 454): computed from the cases, not checked against Gordon's README.
- "Our repository 5–19 Nov": SOURCES.md says pushes 2026-11-05 to 11-19, R119 says from 11-06.
- DS(4606,1536,512): R114 used a clone of 12 Nov; check the live table before release. The enumeration is on the
  complement (4606,3070,2046); the scripts are in reviews/R114 (no Experiment recorded).
- Twins (D12): the building-set search is not a recorded Experiment; the label is the non-exhaustive one.
- Placement mismatch: the Z2-twist cases (2) sit in the Turyn row by certificate and in §7 by the sieve.
- §2 still says the fold is "not in Lean" (rem:fold); §9.3 cites `HasDS.hasSDS_fold`.
- appendix.py not rerun: Appendix A lacks Result res:onezero until C10.

## Build (final)

- `latexmk -outdir=build/c8`: exit 0; 0 LaTeX warnings (no undefined reference or citation); bibtex: only the old
  "missing pages"; over/underfull from §9: one overfull of 2.3 pt (Table tab:state) and one underfull cell.
- §9 is pp. 40–50 (starts at the foot of p. 40, ends three quarters down p. 50): about 9.6 pages of its own, plus the
  holding Figure open (0.4 p.) that floats into p. 41. Above the ~9 pages of D1 by about half a page; not split.
  Appendix D (Table tab:reach) starts on p. 75.
- Test of D3: with two cases in johnson_certified.tsv the build printed 45 elsewhere, 3,328 open and "Lean checks 2 of
  them here"; the file was restored (header only) and everything rebuilt (data/cases.tsv, sieve.tsv, open.tsv unchanged
  against git).
- Scratch helpers (not committed, git-ignored): scratch/c8/ (patch_overview.py, retarget.py, fix*.py, page PNGs).
