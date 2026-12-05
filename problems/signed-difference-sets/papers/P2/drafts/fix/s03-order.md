# Work order s03: Section 3, Counting conditions

Write `sections/new/counting.tex` (section number 3, `\label{sec:family3}`). Frozen text: `sections/counting.tex`
(all of it) and, in `sections/census.tex`, Result `res:onezero` with the two sentences after it (in the run-in part
"Corrections"; only the result and its justification move, the corrections stay in the application section).
Budget: about 900 words (now 1,018 plus the moved result), 1.5 to 2 pages.

## Structure

3.1 Support parity · 3.2 Complement bounds · 3.3 Signed difference sets with one zero

Opening: two or three sentences (the criteria count pairs (x, x+g) by their values and use no characters; what
each gives). The notation Z, d = v − k, k₋ = (k − s)/2 stays, as one sentence.

## Statements

| Label | Becomes | Notes |
|---|---|---|
| `thm:parity` | Theorem (support parity) | Heading: the name only (En7). After the statement, once: for λ = 0 this is the classical bound for weighing matrices of odd order (Wallis–Whiteman §2; Arasu–Seberry Thm 1(iii)); the case d = 1 is in part He–Wu Cor. 4.5. The sentence on Eades and Seberry goes (no source; support audit U5). Keep, as mathematics, why the hypothesis "v odd, λ even" is the same as "v and λ of opposite parity" (for v even the argument forces λ even). |
| `rem:parity` | Corollary (the equality case), label kept | It is formalized and cited later (Theorem `thm:planar` in the appendix), so not a remark (En10): every g ≠ 0 is a difference of two zeros an odd number of times; if d(d − 1) = v − 1, then Z is a planar difference set, written with the group-ring equation. Credit for λ = 0: the equality case for weighing matrices is Christian–Shader (EJC 11 (2004) N1; read `reviews/R66/lit/ejc_v11i1n1.txt` for the exact statement; WP1.18). |
| `ex:parity` | Example | Keep (47, 41, 20) in Z₄₇ with its computation. The sentences "also the example of…", "the smallest case that only this bound excludes…" go (En13; the second is false, evidence log item 5). |
| `thm:complement` | Theorem (complement bounds) | The paragraph before it: use identity (2.3) of Section 2 (`eq:complement`), no Iverson bracket, no "route" language. The proof stays complete. After it: the bounds hold for both signs of s and are strong when μ′ is small, said plainly; one sentence on the nearest counting argument (Arasu–Bayes–Nabavi Thm 3.4). "We found no earlier statement" goes to the report. |
| `ex:complement` | Example | (9, 8, 1) in Z₃² with its computation; (54, 52, 16) may stay as a second instance in one sentence. All provenance goes (En13). |
| `res:onezero` | Proposition, attribution in the name (after Delsarte–Goethals–Seidel and Arasu–Jungnickel–Ma–Pott), label kept | It is printed in our formalized form and its sources are not on disk, so it is not a Result "as published" (En6): state it as now, and give the argument in two or three sentences as the frozen text does (one zero; symmetric up to a translate [dgs71]; the minus points form a partial difference set [ajmp]; integrality of the eigenvalue multiplicities). No "whose Lean proof is ours". |

The unnumbered subsection "The reach of the counting conditions" goes (Hd2). One closing sentence may point to the
further criteria of this kind in the appendix (`thm:planar`, `thm:pdsconverse`, `cor:fullweight`, `prop:exp27`,
`thm:twotorsion`; say "Appendix~\ref{app:technical}").

## For the report (must not be lost)

- The credits to non-archival sources removed here: the ProofXiv note B (Thm 1, the general-λ parity statement
  with equality case and Lean proof, obtained independently), the footnote with the repository dates, ProofXiv
  note A (Prop. 5.1 for d = 2; Thm 3.1 for (9, 8, 1)), Masselot's census for (9, 8, 1). They go to the related-work
  paragraph of the Introduction and the sources table; list each with its statement.
- The counts (`\lrows{ParityRows}`, `\lrows{ComplementRows}`) and that both theorems are new: for the Introduction
  and the criteria table.
- `refs.bib`: an entry for Christian–Shader if there is none; `ajmp` and `ajmp94` are the same paper (use `ajmp`).
