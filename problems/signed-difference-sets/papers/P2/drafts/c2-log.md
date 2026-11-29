# C2 log: the new §3 (Counting conditions), 2026-11-30

Agent's progress notes; the researcher commits.

## Read
frame.md (all), drafts/c1-log.md, sections/preliminaries.tex (§2.4), main.tex, sections/results.tex (opening, old §3.1),
drafts/placement.md (§3 block), build/reach-s3.tex, overview.py, appendix.py, sections/technical.tex (opening, B.1).

## Done
- `sections/counting.tex` (new): `\section{Counting conditions}\label{sec:family3}`, input in `main.tex` right after §2.
  Opening paragraph (the old §3.1 opening, without the full-weight sentence; says both criteria are ours; points to
  `tab:reach-s3`), the notation Z, d, k₋; 3.1 Support parity (`sec:parity`): `thm:parity`, `rem:parity`, the credit
  paragraph, `ex:parity`, one pointer to `thm:planar`; 3.2 Complement bounds (`sec:complement`): a lead-in pointing to
  `sec:carryover` and `eq:complement`, `thm:complement` with proof, the credit paragraph, `ex:complement`; an unnumbered
  closing paragraph naming the Appendix B criteria; `\input{build/reach-s3}`.
- `sections/results.tex`: the old §3.1 "Counting on the support" (153 lines) removed; the label `sec:res-support` is
  dropped (nothing referred to it). The rest is unchanged and still the section "New nonexistence criteria" (now §4).
- `sections/moved-to-appB.tex` (new, holding file): `thm:planar` with proof and its Lean comment, `rem:planar`, its
  "settles" sentence; the old "Full weight" block: its lead-in, `thm:pdsconverse` with proof, `rem:pdsconverse`,
  `cor:fullweight` with proof, the AJMP paragraph. Verbatim (cut by line ranges). Input in `technical.tex` after its
  opening paragraph, under an unnumbered heading. `thm:twotorsion` and `prop:exp27` stay in `technical.tex`. C106 (split
  search) is not in the paper; nothing to move.
- `sections/technical.tex`: the opening now names Sections `sec:family3` and `sec:results` (notation Z, d, k₋ is in §3).
- `appendix.py`: SECTIONS has `counting`, `moved-to-appB`. `overview.py`: LEAN_TEXT, LABEL_TEXT have them;
  `example_case` reads the Example from all sections (was `results.tex` only); a row whose label is still PLANNED prints
  its name without `\ref` (the split search); the legend's "Only it" names `tab:reach` until every reach table
  `reach-s3`…`reach-s7` is input, then the range (`reach_inputs`).

## Statements: text old → new
No statement body changed (theorems, remark, examples, proofs moved by line ranges).
| Label | Lean | Old | New |
|---|---|---|---|
| `thm:parity` | `IsSDS.exists_zeros_of_parity` | heading "(support parity)" | heading "(support parity; signed form of the condition of Wallis and Whiteman for λ = 0, cf. [WW, §2])"; same text |
Prose changed next to statements: after `thm:complement`, "(Theorem twotorsion)" → "(Theorem twotorsion in Appendix B)";
the lead-in of `thm:complement` ("The next bound uses the nonnegative function 1 − D. Write μ′ = …") is replaced by the
§2.4 pointer, which defines μ′ and c₋ as before.

## New text and what it rests on
- Opening: "they use no characters" (both proofs are pair counts); "Both are ours: the first is the signed form of a
  classical condition on weighing matrices, and we found no earlier statement of the second" (the two credit paragraphs,
  unchanged, say the same).
- Pointer after `ex:parity`: `thm:planar` excludes the equality case "under further hypotheses on G and d" (no claim
  beyond the theorem).
- Lead-in of 3.2: G − D as a function is 1 − D, nonnegative, autocorrelation n[g=0] + μ′ with μ′ = v − 2s + λ
  (`eq:complement`, upper sign).
- Closing paragraph: lists the Appendix B criteria that have a statement (planar, full weight with `prop:exp27`,
  (256,246,182)); the split search is only a row of the table.

## Not as frame.md says, or open
- `ex:complement` prints (9,8,1) first and (54,52,16) as the certificate case (decision 35; kept verbatim); the reach
  table's Example column shows (9,8,1). frame.md names the example by (54,52,16).
- The reach table has the row "Split search" (C106, 2 cases) in its Appendix block, with no reference: the statement
  `prop:splitsearch` does not exist until C10. frame.md is not consistent on its place: "§3 … To App. B: … C106", but B1
  says the sieve counts C106 in §6 "so C106 goes to App. B.4, not B.1"; `overview.py` has it in family 3. Left as is.
- "Only it" in the legend and the two Examples still refer to the old `tab:reach` (the old overview table in
  `results.tex`), which also still lists the counting criteria. Retarget when the last reach table is input (C6) and the
  old table goes.
- The heading of `thm:complement` is unchanged ("complement bounds"); that it is ours is said in the opening and in its
  credit paragraph.

## Left for later steps
- C10: place `moved-to-appB.tex` in B.1; write `prop:splitsearch`; `rem:pds` (§2) and §3's closing paragraph point to
  the appendix by label only.
- C3–C6: `results.tex` opening and `tables.tex` still describe the old `tab:overview`.
- C11: the introduction says "Section sec:results proves the new criteria".

## Build
(filled in below)
`python appendix.py`: 81 statements (as before; the rows of `thm:parity`, `thm:complement` now come first after §2, those
of `thm:planar`, `thm:pdsconverse`, `cor:fullweight` open Appendix B). `python overview.py`: 68 rows in 5 reach tables.
`latexmk`: exit 0, 48 pages (as before), no LaTeX warnings, no undefined references; 38 box notices as before, one of
them changed (the Underfull \vbox, badness 1331 → 6300, at a page break). §3 is pp. 5–7 of build/main.pdf (starts at the
foot of p. 5, table at the top third of p. 7; about 1.7 pp). Pages rendered and read. Statements 3.1–3.5; the old section
"New nonexistence criteria" is now §4, Appendix B starts with B.1 `thm:planar` … B.5 `cor:fullweight`.
