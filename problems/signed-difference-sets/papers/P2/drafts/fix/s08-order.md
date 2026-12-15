# Work order s08: Section 8, Combining several quotients

Write `sections/new/lines.tex` (section number 8, `\label{sec:family7}`; title "Combining several quotients").
Frozen text: `sections/lines.tex` (all of it) and, in `sections/census.tex`, Remark `rem:c7c49` (old 9.3). Budget:
about 2,300 words (now 2,329 plus the new proof).

## Structure (Hd6)

8.1 Line sums on Z_p² (`\label{sec:lines}`) · 8.2 Twisted contractions and Tan's multiplier theorem
(`\label{sec:channels}`)

The coined words are few and each is defined (En9, Cv31, Cv32): "channel" is this paper's name, so "twisted
contractions, which we call channels", attributed to nobody; "line tomography", "join", "owner" only if kept as
defined terms, otherwise plain words.

## Statements

| Label | Becomes | Notes |
|---|---|---|
| `thm:ils`, `rem:ils` | Result (Iiams–Liebler–Smith, as published) + Corollary (the form we use) | En3. Their papers are not on disk: keep the frozen wording of the published identity (the remark's inversion formula), with "see", and list it in the report. New label `res:ils`. |
| `thm:tomosq`, `ex:tomosq` | Theorem (a name that describes it: line sums at n = p²); Example | Ours. |
| `thm:lineblocks` | Theorem (line blocks) | Its proof rests on Theorem `thm:block`, which is now in Section 4.2 (`sections/characters.tex`, new form: for a quotient H = Z_{p^j} × K, pa − S = η p^a (P − p)[h_0]); adapt the notation ("with r = 1" is j = 1). The frozen sentence after it, that the formalization has the fibre relations with the maps and the inversion identity as hypotheses (En11), leaves the text: if the printed theorem is more general than what is formalized, it is a `theoremd`, and the report says exactly what is formalized. |
| `rem:c7c49` (moved in) | `propositiond` with a FULL proof, in 8.1 | St7, the user's decision: no signed difference set with n = 196 in Z₇ × Z₄₉ (parameters as in the frozen remark). The frozen remark is a five-step sketch; the full argument is claim C112 (`../../claims/C112.md`, with the review named there). Write the proof in full from those. If a step cannot be made complete from what is on disk, say so in the report and mark the place; do not paper over it. |
| `thm:tan`, `rem:tan` | Result (Tan Thm 3.4, Lemma 3.3, as published; `reviews/R56/tan2018.txt`) + Corollary (the form we use) | En3. New label `res:tan`. |
| `thm:signedam`, `rem:arasuma` | Theorem (a descriptive name; the signed form of Arasu–Ma) | En7: heading the name only; credit after the statement, once (Arasu–Ma 2001 Lemma 3.2, Thm 3.1, not on disk: the frozen wording, "see"). The remark with the published form becomes that credit sentence or a Result before the theorem. One sentence may mention the extension to a non-cyclic group (claim C115, `../../claims/C115.md`, review R127: five cases, not formalized) if the item list has a decided wording for it; otherwise put it in the report. |
| the run-in part "Joins" | A `\paragraph`, or part of 8.2 | Hd3. |

The unnumbered subsection "The reach of the line and channel criteria" goes (Hd2); one closing sentence may point to
Appendix~\ref{app:technical}.

## For the report

Credits to non-archival sources, counts and "is ours" statements removed, each with its statement; published forms
not checked; the cut to make in `sections/census.tex` for `rem:c7c49`; the exact relation of each printed theorem to
what is formalized, where they differ.
