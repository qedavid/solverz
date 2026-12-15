# C1 log: rewrite of §2 (Preliminaries), 2026-11-29

Agent's progress notes; the researcher commits.

## Read
frame.md (all), revision.md 26, 31, 44–50, preliminaries.tex, introduction.tex, main.tex, findings F3, F4, F16, F17,
R110 (C110 part), placement.md §2 block, claims C108–C110, appendix.py, overview.py (Known list, `ref`).

## Findings before writing
- **The fold** (record: `scratch/crosstables2/inventory.md` §C1 "Folding a DS over a Z2 direct factor (classical; new as an
  SDS bridge)"; named as a bridge in `open-items.md` §3 "Stage 3": "bridge lemmas (DS → SDS, group-invariant weighing
  matrix → SDS λ = 0, the fold)"): G = ⟨u⟩ × H, u of order 2, D a (v,k,λ) difference set, D = D0 + u·D1; the ring map
  u ↦ −1 sends D to X = D0 − D1 ∈ {0,±1}^H with XX^(−1) = n, so H has an SDS (v/2, k−λ, 0). Checked on 5,553 listed
  difference sets by `scratch/crosstables2/stage2/t5/verify_fold.py`; **not in Lean, not reviewed** (stage2/progress.md:154,
  166). No source is recorded for it ("classical"). Printed as a Remark "proved on paper" with its two-line proof.
- The bridges DS → SDS and CW → SDS are not Lean statements either (no DS or weighing-matrix definition in the library;
  `CirculantWeighing.lean` only unfolds the first-row form for CW(195,100)). Printed as text with citations (Gordon §1,
  He–Wu §1, Arasu–Hollon, Tan).
- The current §2 has **no description of Gordon's table** (it is in the introduction's first paragraph and in
  `method.tex`), so nothing moved to `drafts/s9-material.tex`; the file was not created.
- The failures (C108, C109) are not in any built section yet (only `drafts/constructions.tex`); §2.4 points to
  `sec:res-multipliers` with a `% C5` comment to retarget to `sec:family6`.

## Done (2026-11-29)
- `sections/preliminaries.tex` rewritten: 2.1 Notation (`sec:notation`), 2.2 Basic facts (`sec:basics`), 2.3 Difference
  sets, weighing matrices and partial difference sets (`sec:beside`), 2.4 How classical arguments transfer
  (`sec:carryover`; `eq:complement`, `tab:carryover`). Pages 2–5 of build/main.pdf (about 3.4 pp).
- `sections/moved-from-s2.tex` (new, holding file): Table known with its sentence; `thm:turyn` + its sentence; `thm:ma` with
  the Lean paragraph, `rem:ma-general`, the divided-contraction sentence and comments, `rem:ma-cyclic`; `thm:modq`;
  `thm:selfconjvalue` + its Lean sentence + `rem:selfconjvalue`; `thm:descent` + `rem:descent`; `thm:mcfarland` +
  `rem:mcfarland`; the contracted multiplier paragraph (C10, C16); `thm:exempt` + `rem:exempt`; `thm:partial` + its sentence
  + `rem:partial`; `thm:fbound`; `thm:kronecker`; the Baumert sentence (C52) and the "moved" comment; `thm:wilbrink`.
  Verbatim (checked by diff against the old file) except: one "Lemma~\ref{lem:contraction}" → "Result~…", and the Table
  known sentence ("the results of this section" → "the known results we use"). Input right after `\section{…}` in
  `results.tex`, under an unnumbered heading; these statements are now numbered 3.x.
- Dropped labels (nothing referred to them): `sec:selfconj`, `sec:multipliers`, `sec:fielddescent`, `sec:wilbrink`,
  `rem:carryover` (now prose in `sec:carryover`).
- `eq:complement` moved from `results.tex` (Multipliers) to §2.4; `results.tex` now cites it and repeats the formula inline.
- Result environment: `\newtheorem{result}[theorem]{Result}` in `main.tex`; `appendix.py` ENVS and its reference word;
  `overview.py` `RESULTS` (reference word for the four labels) and `moved-from-s2` in `LEAN_TEXT`, `LABEL_TEXT`;
  `appendix.py` SECTIONS has `moved-from-s2`.
- Hall fix: the First Multiplier Theorem is cited as `\cite[Thm.~3.1]{hall-ryser51}` in §2.4 (the old uncited sentence
  was in `rem:carryover`, replaced).
- `python appendix.py`: 81 statements. `latexmk`: exit 0, no LaTeX warnings, no undefined references; 48 pages (45
  before); one new box notice (Underfull \vbox, badness 1331, on the holding file's page 6).

## Statements: text old → new
No statement body changed. Changes of form only:
| Label | Lean | Old | New |
|---|---|---|---|
| `lem:square` | `IsSDS.sum_sq` | Lemma [Gordon L1.1] | Result, same heading and text |
| `lem:translate` | `IsSDS.translate`, `IsSDS.neg` | Lemma, no source | Result (translates and −D; see Gordon §1 and the proof of He–Wu Thm 4.4), same text |
| `lem:contraction` | `abs_contract_le`, … (CLOSER) | Lemma [He–Wu L4.1, Gordon L5.2; cf. BJL] | Result (the contraction lemma; same sources), same text |
| `thm:pds` | `IsPDS.isSDS_minusZero`, `IsPDS.hasSDS` | Theorem [He–Wu, proof of Thm 5.3] | Result, same heading and text |
The reference words followed ("Lemma~\ref{lem:contraction}" → "Result~\ref{…}", 32 places in results, technical, method,
tables, open, constructions, the holding file, the figure caption); some sit inside statements of `technical.tex` and
`results.tex` (reference word only). Lean not re-read for these (no mathematical change).

## New text and what it rests on
- 2.1: Fourier inversion and the character rules: standard; the equivalent form of the defining equation as before.
- 2.2: "s is determined up to its sign, and we may take s ≥ 0": `lem:translate`.
- 2.3: DS = SDS without −1 (Gordon §1); G-invariant weighing matrix ⇔ SDS with λ = 0 (Gordon §1; Arasu–Hollon, Tan);
  `rem:fold` proved on paper (record: crosstables2/inventory.md §C1), marked "not in Lean".
- 2.4: list of character-only results = the list of the old `rem:carryover`; cost μ′ and the contracted cost cμ′
  (c²|H| ∓ 2cs + λc, as in `thm:partial` (1)); failures only named, with citations (C108, C109; R109, R110); Ma–Schmidt's
  non-cyclic form "open" with the (9,8,−1) set satisfying its conclusion (R110 F2.3; decomposition rechecked by script).

## Left for later steps
- C3: `rem:ma-cyclic` (holding file, verbatim) still says the cyclic hypothesis "cannot be dropped" and that the
  non-cyclic bounds "do not apply"; §2.4 now says "open" (R110). Rewrite as Example + Remark in §4.
- C5: retarget §2.4's pointer `sec:res-multipliers` to `sec:family6`; the failures are in no built section yet (only
  `drafts/constructions.tex`).
- C11: `introduction.tex` lines 32 and 63 and `results.tex` line ~25 / `overview.py` (old overview table) still say the
  known results are in Section 2.
- Drafts not touched: `drafts/constructions.tex` (12, 21), `drafts/open.tex` (157) say "Theorem~\ref{thm:pds}",
  `drafts/method.tex` "Lemma~\ref{lem:contraction}"; change to "Result" when merged.
- `drafts/s9-material.tex` not created: the old §2 had no description of Gordon's table.
- The fold and the weighing-matrix bridge have no Lean statement and no review (stage 3 of open-items.md §3).
