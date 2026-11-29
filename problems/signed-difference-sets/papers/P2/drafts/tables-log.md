# Tables log (decision 40, items 1 and 2), 2026-11-29

## Findings before writing

- `tab:reach` is in §6 (`sections/tables.tex` l. 71 `\input{sections/reach}`); `sections/reach.tex` is written by
  `reach_table.py` from `data/reach.tsv` (34 tests: label, name, settled, reach, note, own, unique). It is at the baseline tag
  `p2-baseline-3` too. Refs: results.tex l. 6, 112, 267, 380, 487, 657; tables.tex l. 64.
- Overlap with the §3 overview: Settled and Unique ("only it") for the 18 tests of §3 criteria. The other 16 tests are §2
  results (Turyn, Ma, Schmidt, Wilbrink) and appendix criteria.
- Decision: the overview absorbs `tab:reach`. One table in §3: the §3 criteria with all columns, then a block "other criteria"
  with the remaining tests (settled, reach, only it), so "only it" keeps its meaning (against all 34 tests). The table
  carries both labels `tab:overview` and `tab:reach`, so every existing `\ref{tab:reach}` stays valid without editing it.
- `reach.tsv` labels some tests by a stale pointer (Divided contraction and Ma with a second modulus under `thm:ma`); the
  overview maps tests by name, so the pointer agent's fixes don't break it.
- Settled per §3 criterion: from instances.csv at the baseline (the Solutions and Lean modules the section text counts).
  Note: reach.tsv says "Inertia rule" settled 45, the section's \zrows{Z77} is 44.

## Done

- `overview.py` (new): writes `build/overview.tex` (Table `tab:overview` = `tab:reach`, §3) and `build/known.tex`
  (Table `tab:known`, §2). Wired into `latexmkrc` after numbers.py. Reuses numbers.py (baseline tag, `fmt`) and appendix.py
  (CLOSER, claims' Lean names, `declared`).
- Overview: 27 §3 criteria (every §3 statement with its own case count; joins and the other certificate templates stay in
  Appendix B). Settled = rows of instances.csv at the baseline whose Solution or Lean row module the section text counts
  (same as its \zrows/\lrows). Reach/Only it = baseline reach.tsv by test name; a criterion with several tests or a
  partial test gets indented sub-rows; --- = no test (search too slow). Then "Other criteria": the 15 remaining tests
  (§2 and Appendix B), reference read from the working reach.tsv (picks up the pointer agent's relabels, e.g. prop:marked).
- Example column: the first case of the criterion's Example env in results.tex, found once in the baseline table with
  status none (9 Examples, all matched); otherwise the smallest (v, k) case the criterion settles.
- Lean names: one per criterion (three for Thm smallexp), each asserted to be among appendix.py's names for the label (or
  named in the section text: exists_translate_fixed_of_autocorr' in Rem. mcfarland) and declared. Grepped all 47
  separately: each is declared once (maCombRule's second hit is not_hasSDS_of_maCombRule).
- Known: 23 rows (16 results of §2 plus 7 forms from its remarks; the 6 published forms of the "proved in" remarks marked
  "not in Lean", Rem. mcfarland's integer form is in Lean). Contracted multiplier theorem (no label; claims C10, C16) and Baumert's method
  (no label; C52, its search certificate) included. Cite keys asserted against refs.bib.
- Text: results.tex intro gets the reach paragraph (moved from tables.tex) and `\input{build/overview}`; tables.tex keeps
  one sentence pointing to Table overview, `\input{sections/reach}` removed; preliminaries.tex gets one sentence and
  `\input{build/known}`; main.tex comment for tables.tex.
- `reach_table.py` and `sections/reach.tex` are no longer used (the pointer agent edited both meanwhile); delete once it is done.
- Build `latexmk -outdir=build/tables`: no undefined references; no overfull/underfull box in the two tables. New
  underfull boxes vs. the 17:33 build are in method.tex's tab:tests and tables.tex's tab:settled (reference widths) and an
  overfull 4.2pt in figures/open.tex: not from these tables.
