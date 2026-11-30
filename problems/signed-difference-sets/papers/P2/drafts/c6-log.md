# C6 log: the new §7 (Lines and channels), 2026-11-30

Agent's progress notes; the researcher commits. Another agent edited credits at the same time (counting.tex,
drafts/constructions.tex, technical.tex, moved-to-appB.tex, refs.bib); counting.tex was not touched here.

## Read
frame.md (all), c1- to c5-log, results.tex (all), moved-from-s2.tex, technical.tex (opening, "Lines", "Channels and
joins"), moved-to-appB.tex (structure), the openings and closes of counting, primeonce, descent, placement.md (§7 block),
build/reach-s7.tex, overview.py, appendix.py. No Lean file read: no statement body changed.

## Done
- `sections/lines.tex` (new): `\section{Lines and channels}\label{sec:family7}`, input in `main.tex` after §6. Written by
  `build/c6/assemble.py` from line ranges of the old `results.tex` and `technical.tex` (statements and proofs verbatim
  unless listed below).
  - Opening (new): one quotient at a time so far; lines and channels; both published results hold for signed difference
    sets; what is ours; pointer to `tab:reach-s7`.
  - 7.1 Lines on a non-cyclic Sylow subgroup (`sec:lines`): lead-in (old, without the table pointer); `thm:ils` (Result),
    `rem:ils`; the line tomography paragraph, `fig:lines`; `thm:tomosq` with proof and credit, `ex:tomosq`; a lead-in to the
    owners; `thm:lineblocks` with proof and its paragraph (from Appendix B); the McFarland / Iiams–Liebler–Smith credit
    sentence.
  - 7.2 Channels and joins (`sec:channels`): lead-in (old; names only `thm:signedam`); `thm:tan` (Result), `rem:tan`, its
    count paragraph; `thm:signedam` with proof, `rem:arasuma`, the X₀ sentence; *Joins*: the idea, `eq:join` and its
    paragraph (ends at the five joins, "of Appendix B").
  - The close: an unnumbered paragraph naming the Appendix B criteria, `\input{build/reach-s7}`.
- `sections/results.tex` removed. Its opening is not kept: the conventions are in §2's opening; the reach explanation
  (what reach and only-it are, how the scripts were validated, `data/reach-scan`) moved into `tables.tex` in place of the
  sentence that pointed to `tab:overview`. `\input{build/overview}` is gone.
- `sections/moved-to-appB.tex`: new block "Lines and channels: special criteria" at the end: `thm:dichotomy` with proof
  and its paragraph, verbatim except the two reference changes below. `thm:z3z3`, `prop:ownership`, `prop:ruleD`,
  `prop:ruleT`, the five joins, `prop:twoadic`, `prop:spike` were in `technical.tex` already and stay there.
- `sections/technical.tex`: `thm:lineblocks` (statement, proof, paragraph) removed; the opening names `sec:family7`.
- `sections/moved-from-s2.tex`: now input by `main.tex` after §7. Holds Table known, the Baumert sentence and, new,
  `\input{figures/open}` (it was the last line of `results.tex`; frame: the introduction's figure, C11).
- Reference words "Theorem" → "Result" for `thm:ils` (lines 3, technical 3, characters 1, preliminaries 1, method 1,
  tables 1) and `thm:tan` (lines 3, technical 4, moved-to-appB 1, preliminaries 1, method 1, tables 1); some inside
  proofs of Appendix B (reference word only).
- `introduction.tex`: the three `sec:results` → `sec:family7` (Tan's channels "next to their use") and
  `sec:family3`–`sec:family7` (twice).
- `appendix.py`: SECTIONS has `lines`, not `results`. 91 statements, as before.
- `overview.py`: RESULTS has `thm:ils`, `thm:tan`; LEAN_TEXT, LABEL_TEXT have `lines`; `build/overview.tex` is no longer
  written (`overview()` still runs for its checks; the function and CRITERIA are now dead weight: remove at C10/C11); a
  temporary alias `\label{tab:reach}` on `tab:reach-s3` while `counting.tex` still names `tab:reach` (below).

## The retargeting of `tab:reach` / `tab:overview`
| Place | Old | New |
|---|---|---|
| `ex:halving` (characters) | no criterion of Table reach | no criterion of Tables reach-s3–reach-s7 |
| `ex:cube` (characters) | no other criterion of Table reach | … of Tables reach-s3–reach-s7 |
| `ex:inertia` (descent) | another criterion of Table reach | … of Tables reach-s3–reach-s7 |
| `ex:ruleR` (primeonce) | "No criterion of Table reach excludes it." | "No other criterion of Tables reach-s3–reach-s7 excludes it." ("other" added: the sentence follows rules R, W and T, which settle it; C4's note) |
| `tables.tex` | Table overview in Section results gives the reach … | Tables reach-s3–reach-s7 give the reach …, with the explanation from the old opening |
| reach tables' legend | Table reach | the range, by `reach_inputs()` itself (checked in `build/reach-s3.tex`) |
| `drafts/method.tex`, `drafts/open.tex` | Table reach | the range (drafts; not built) |
| `sections/method.tex` | — | had no such reference |
| **`ex:complement` (counting.tex)** | Table reach | **not edited** (file locked). The alias makes it print the number of `tab:reach-s3`. To do: replace `Table~\ref{tab:reach}` by `Tables~\ref{tab:reach-s3}--\ref{tab:reach-s7}` in counting.tex; the alias in `overview.py` then drops out by itself (delete its two lines). |
`tab:families` is not used as a target: nothing inputs `build/families.tex` yet (C11).

## Statements: text old → new
No statement body changed.
| Label | Lean | Old | New |
|---|---|---|---|
| `thm:ils` | `TomographyFlat.sum_contract_flat`, `Tomography.sum_contract_lines` | Theorem | Result, same heading and text |
| `thm:tan` | `IsSDS.exists_channel_twist`, `IsSDS.exists_channel_shift` | Theorem | Result, same heading and text |
| `thm:signedam` | `ArasuMa.exists_x0_of_a1Base`, `ArasuMa.two_mul_sub_le` | heading "(signed Arasu–Ma; for λ = 0: Arasu and Ma [L3.2, T3.1])" | heading "(signed Arasu–Ma; signed form of the theorem of Arasu and Ma for λ = 0, cf. [L3.2, T3.1])"; same text |
| `thm:lineblocks` | `LineBlocks.IsSDS.fibreTypes`, `FibreBlock.IsSDS.rigid_fibres` | Appendix B | §7 (Theorem 7.5), verbatim |
| `thm:dichotomy` | `CentreDichotomy.dichotomy`, `CentreDichotomy.sq_dvd_of_const_mod` | §3.8 | holding file (B.11), statement verbatim; proof: "The contracted form of Result mcfarland gives" → "Result contracted gives", "Theorem tan" → "Result tan" |
Reference words inside proofs and remarks: `rem:ils`, the proof of `thm:tomosq`, `rem:tan`, the proof of `thm:signedam`
("Theorem ils/tan" → "Result").

## New prose and what it rests on
- Opening: "Both results are published, the identity for difference sets and the channel theorem for weighing matrices"
  (the titles of [ils] and [tan] in refs.bib; neither paper opened); "the identity is linear in D and the channel theorem
  is a character argument, so both hold for signed difference sets" (§2.4 lists both among the results that transfer).
  Ours: line tomography as a search, `thm:tomosq`, `thm:lineblocks`, `thm:signedam`, the joins as complete tests (the
  credit sentences of the old text).
- Lead-in to `thm:lineblocks`: the old paragraph's first sentence, with "the block structure at n = p^{2a} (Theorem
  block in Appendix B)", and "At n = q² the owners determine k" (the theorem's formula for k).
- Dropped from the old paragraph: the list of the Appendix B criteria (now in the close) and "the Turyn–Ma method on such
  groups is Ma and Schmidt's" (said in the paragraph after `thm:lineblocks`).
- Join paragraph: the last sentence ("Two further criteria … Proposition modqsplit") dropped; `prop:twoadic`,
  `prop:spike` are in the close, `prop:modqsplit` in §5's close.
- Close: the Appendix B criteria in the words of their own headings and texts.

## Not as frame.md says, or open
- `ex:complement` still names `tab:reach` (above).
- Table known and Figure open now print after §7's reach table, under the holding heading (p. 32–33), until C11.
- The tomography sentence says "settles Z44 + Z90" (264 + 12 = 276) while the reach table credits 278 to the row
  (Z109 too, as placement.md notes): verbatim, not changed.
- `thm:lineblocks` and its proof cite `thm:block`, which is in Appendix B (holding file): a forward reference from §7.
- No Example for `thm:lineblocks` (the table prints its smallest case, (50,37,12)); none added.
- §7 is pp. 28–32: about 3.6 pp of text and the figure plus the table (frame: ≈ 3 pp).
- `overview.py`: the old `overview()` and its CRITERIA list remain as code.
- frame.md not edited (C6 box; its note that `ex:ruleR`, `ex:inertia` name the old table).
- Drafts: `drafts/open.tex` still refers to `sec:res-ma`, `sec:res-pgroup`, `sec:res-lines`, `sec:res-slice` and says
  "Theorem~\ref{thm:ils}"; change when merged (C8).
- F25 (the spike rule's link to the open Lander case) is not mentioned in §7, as frame says (§9).

## Build
`python appendix.py`: 91 statements, 12 cite General/. `python overview.py`: 27 criteria, 23 known results, 68 rows in 5
reach tables. `latexmk -outdir=build/c6`: exit 0, 58 pages (58 before), no LaTeX warnings, no undefined references, 48 box
notices (48 in build/main.log), none from `lines.tex`. §7 is pp. 28–32 (opening and 7.1 p. 28, figure and `thm:tomosq`
p. 29, 7.2 p. 30, joins and the close p. 31, the table pp. 31–32); statements 7.1–7.9; `thm:dichotomy` is B.11 (p. 47).
Pages rendered to `build/c6/p-28…33.png` and read (28–32, from the build before the last one-phrase change in the
close). Scripts: `build/c6/assemble.py`, `edit.py` (git-ignored); the files before the step are `build/c6/*.before.*`.
