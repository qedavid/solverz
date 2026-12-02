# Work order s07: Section 7, Multipliers

Write `sections/new/multipliers.tex` (section number 7, `\label{sec:multipliers}` on the section; title
"Multipliers"). Frozen text: `sections/descent.tex`, the part of the opening that concerns multipliers and lines
127 to the end (old 6.2 "Multipliers", old 6.3 "Orbit counting", "The reach of …"), and
`drafts/fix/moved-from-descent.tex` (what already moved to Section 2.4). The first 126 lines are Section 6 (another
writer, at the same time). Budget: about 2,800 words (the frozen part has about 3,300), plus the printed sets.

This section holds the paper's main negative result: the analogues of Hall's multiplier theorems do not hold for
signed difference sets. A specialist must find it from the table of contents (St5) and must be able to check each
counterexample from the page (En5).

## Structure (St5)

7.1 Results that carry over · 7.2 Counterexamples to the First and Second Multiplier Theorems · 7.3 The multiplier
−1 · 7.4 Multiplier theorems via G − D · 7.5 Orbit counting (`\label{sec:orbits}`)

The section opens with what does not hold and why (two or three sentences). Section 2.4 already has the definition
of a multiplier and of a multiplier up to sign, McFarland's theorem with its two corollaries, the set M(n, e), and
the element W of `eq:w` with the sentence on how a multiplier theorem is proved. Do not repeat them (Cv23, Cv26);
refer to them. Section 2.2 has identity `eq:complement` for G ∓ D and `eq:complementquot` for quotients.

## Statements

| Label | Becomes | Notes |
|---|---|---|
| `thm:exempt`, `rem:exempt` | Result (as published: Gordon–Schmidt, proof of Thm 3.1; Arasu–Xiang) + Corollary (the form we use) | En3. `scratch/r-theoremA/lit/gs-survey.pdf` is Gordon–Schmidt's survey: read the proof of its Thm 3.1 there. The remark's content (the published form drops the condition at a self-conjugate prime without the parity hypothesis; for H ≠ 0 the parity is automatic) goes into the Result and one sentence. New label `res:exempt`. A pointer to Remark `rem:wilbrinkquot` (Section 5) may stand here. |
| `thm:partial`, `rem:partial` | Result (as published) + Corollary (the form we use) | En3: the frozen Result has hypotheses (the list L, conditions (1), (2)) that no source has; it is our form. Published form: Leung–Ma–Schmidt Thm 1.4 or Gordon–Schmidt Thm 3.1, from a source on disk (the survey; `scratch/r-mcfarland/lit/schmidt-multipliers.pdf`). New label `res:partial`. After it: the decided sentence on McFarland's M-function form (review R122: it carries over; credit McFarland's thesis via Leung–Ma–Schmidt 2014 §5 and Miller 2025 Thm 6; not formalized; no counts): find the decided wording in the item list (R122, WP1.16, WP2.8). |
| `ex:fmt`, `ex:smt`, `ex:multconj` | Propositions | En5, Cv35: "The analogue of the First Multiplier Theorem does not hold for signed difference sets: …", with THE SET PRINTED (its elements with coefficient +1 and with −1, or orbit representatives under a stated group) so that a reader can check it. A long set goes into a numbered table (write it in your file after the proposition; the main session decides whether it moves to the appendix). Take each set from the repository (the Lean row the frozen text names, under `lean/SignedDifferenceSets/`, or `objects/` in the problem folder) and VERIFY it with a script of your own in the problem folder's `scratch/` (its parameters; that the stated t is not a multiplier up to sign). Lean names leave the text. For the conjecture: "its analogue for signed difference sets is false". |
| the table `\input{build/existence-nonmult}` and its counting paragraphs | The table stays; two sentences each (Mt8) | The table is generated (`existence.py`); keep the `\input`. The counts in the two paragraphs are macros: keep only what the two sentences need. "Numerical multiplier" is now "multiplier up to sign" (Cv28); the table's caption is generated: report what must change there. |
| `ex:johnsen` | Proposition (the analogues of two of Johnsen's conditions do not hold), the set printed | As above. |
| `prop:johnsensigned` | Proposition (a descriptive name) | Ours. |
| `lem:pointmass` | Lemma | Keep a short name if the text refers to it often. |
| `thm:defectmult` | Theorem (a second multiplier theorem via G − D) | En7: heading the name only; credit after the statement, once (Hall, Menon; see Leung–Ma–Schmidt Result 1.2). En4: no "let s be an integer with s² = …" when s is the coefficient sum. |
| `thm:ramified`, `rem:ramified` | Theorem (multipliers at a prime dividing v and n); the remark stays a Remark if short | Credit after the statement: for difference sets Miller Thm 7 (`scratch/r-mcfarland/lit/miller.txt`). Compare Theorem `thm:ruleR` of Section 5 in one sentence. |
| `prop:ruleq` | Proposition (forced cosets) | En8: no "rule Q". "Forced" and "free" become Definitions if they are used as terms (En9). |
| `prop:forced` | Proposition (forced zeros) | |

"What survives / What fails / The repair" go as headings (Hd4, Cv31). The unnumbered subsection "The reach of the
descent and multiplier criteria" goes (Hd2); one closing sentence may point to Appendix~\ref{app:technical}.

## For the report

Credits to non-archival sources, counts, "is ours" and "we found nowhere" sentences removed, each with its statement;
the sets you printed, with where you took them from and how you verified them (script and output in `scratch/`);
published forms not checked; what must change in the generated table of `existence.py`.
