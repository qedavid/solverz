# Work order s06: Section 6, Field descent

Write `sections/new/fielddescent.tex` (section number 6, `\label{sec:family6}`; title "Field descent"; keep
`\label{sec:fielddescent}` on its first subsection, or on the section if it has no subsections). Frozen text:
`sections/descent.tex`, lines 1–126: the part of the opening that concerns field descent, and the subsection "Field
descent" (old 6.1). The rest of that file is Section 7 (another writer, at the same time). Budget: about 1,500 words.

## Structure

A short section. Suggested: 6.1 The field descent bound · 6.2 Descent to the decomposition field (unramified
descent, Kronecker's lemma, the inertia theorem). Choose headings that tell a specialist what is there (Hd5, Hd6).

## Statements

| Label | Becomes | Notes |
|---|---|---|
| `thm:fbound` | Result (Schmidt, as published) + Corollary (the form we use), if the frozen statement is our form | En3. Schmidt's lecture notes are not on disk; Tan's Result 2.12 is (`reviews/R56/tan2018.txt`): quote the published form from Tan and cite Schmidt through it. New label for the Result: `res:fbound`. |
| `thm:unram` | Theorem (unramified descent) | Ours. Its proof used "Result 6.9" (the contracted multiplier theorem), which is now Corollary `thm:contracted` in Section 2.4; the set of the multipliers is M(n, e) of `eq:mset`. |
| `thm:kronecker` | Result (Arasu–Ma Lemma 1; Leung–Schmidt Result 2.5) | As published if a source on disk has it (Tan; `scratch/r-theoremA/lit/gs-survey.pdf`; `scratch/r-mcfarland/lit/`); otherwise the frozen wording with "see", listed in the report. |
| `thm:inertia`, `ex:inertia` | Theorem (inertia); Example | Ours; the proof complete. The Example keeps its computation; the provenance sentences go (En13). |
| `rem:leungschmidt` | A `resultd` (Leung–Schmidt Thms A, B, not formalized) or one sentence with the citation | En2, En3. Leung–Schmidt's paper is not on disk: keep the frozen wording of what the theorems say, with "see". |

Also for this section (the item list; `drafts/completeness-decisions.md`, the night decisions): the remark on
"Theorem A" with the four conditional cases (experiment E35, the orbit tests), decided as "full §6 remark now". Find
it by "Theorem A" in the item list and in `drafts/night1-results.md`; write it as the guide asks (a Remark, short,
the conditional nature stated plainly, no file names). If its place is the multiplier section, say so in the report
and do not write it.

The unnumbered subsection "The reach of the descent and multiplier criteria" belongs to Section 7's writer; you add
at most one closing sentence pointing to Appendix~\ref{app:technical}.

## For the report

Credits to non-archival sources, counts and "is ours" statements removed, each with its statement; published forms
not checked; the Lean facts of the examples.
