# Work order appA: Appendix A, Further criteria (two writers, one after the other)

The appendix states the criteria that settle cases of the table beyond those of Sections 3 to 8: certificate
templates, criteria with hypotheses checked case by case, and results for single parameter sets. The main text uses
none of it; it documents, in mathematical language, the formalized criteria behind the counts (Mt11). It was never
rewritten: it is in the old style throughout (counts, "is ours", Lean names, "proved on paper", rule letters, Iverson
brackets, run-in heads made three ways). Frozen text: `sections/technical.tex` (as it is in the working tree: two
short pointer paragraphs already stand where Remark `rem:defect` and Theorem `thm:block` moved to Section 4.2).

- **Part 1** (key `appA1`): the frozen lines 1–417, that is, "Counting conditions", "Characters and self-conjugacy",
  "A prime dividing n once". Write `sections/new/technical-1.tex`: `\section{Further criteria}\label{app:technical}`,
  an opening of three or four sentences (what the appendix is; that the main text does not depend on it; that its
  subsections follow Sections 3 to 8), then A.1 Counting conditions (`app:tech-counting`), A.2 Self-conjugacy and
  character values (`app:tech-characters`), A.3 Primes dividing n exactly once (`app:tech-primeonce`). Report:
  `drafts/fix/appA1-report.md`. Budget: 3,300 words (now about 4,300), strict.
- **Part 2** (key `appA2`): the frozen lines 418–996, "Field descent and multipliers", "Lines and channels". Write
  `sections/new/technical-2.tex`, starting with `\subsection`: A.4 Field descent (`app:tech-descent`), A.5
  Multipliers (new label `app:tech-multipliers`; with the orbit-counting criteria), A.6 Combining several quotients
  (`app:tech-lines`). Report: `drafts/fix/appA2-report.md`. Budget: 4,400 words (now about 6,100), strict.

Both use the item list `drafts/fix/items-appA.md` (mark the other part's items "part 1" or "part 2") and
`drafts/fix/appA-carry.md`, which lists what the appendix inherits from the rewrite of Sections 3 to 8 (new kinds
and notations of the statements it refers to, places to fix). Check with
`python drafts/fix/check_section.py sections/new/technical-1.tex 13` (any number; the appendix letter does not matter
for the check).

## How this differs from a theory section

- The statements stay what they are: every numbered statement of the frozen appendix is formalized unless the
  frozen text says "proved on paper" or "not in Lean". Keep each one, with its label, in its family. Chains by
  reference are fine here (En12): "under the hypotheses of Corollary~\ref{thm:ma}" or "in the setting (M)" of
  Section 4.2 (`sections/characters.tex`) is the right way to state a hypothesis.
- A "Remark (proved on paper)" becomes a statement with a dagger and its proof (`propositiond`, `lemmad`) if it is
  a result; a sentence if it is an aside; and goes to the report if it is neither needed nor formalized (En2). A
  stale "proved on paper" (the support audit, `drafts/support-audit.md`, section "Appendix B", lists which Lean
  theorems exist) loses the words and the dagger.
- Proofs are the paper's own: keep every step, convert the notation with care (the group-ring equation, the
  Kronecker delta, `[g]` only for group elements), display what the argument turns on. Re-derive each converted
  formula; do not pattern-replace.
- No counts ("it settles N cases": the criteria table has them), no "is ours", no Lean names, no rule letters
  ("rule E", "rule D", "rule T", "rule Q": a descriptive name, and the number), no "a case dies", "the box",
  "owner" unless defined; credits once, at the statement, from sources that were read.
- Structure: numbered subsections A.1 to A.6, below them one run-in level (`\paragraph{…}`) with names that tell a
  specialist what is there. Each subsection opens with one or two sentences that tie it to its section of the main
  text. Where several statements share a setting, name it once (the guide, "Nothing twice").
- Hypotheses "checked case by case" (a certificate, a list, a search result given as a hypothesis): say so plainly
  in the statement ("Suppose that … (a finite check)"), as the frozen text does; do not hide it and do not explain
  the search (the searches appendix does).

## Part 1 only

- The symmetry statement of Theorem `thm:pdsconverse` is what Proposition `res:onezero` (Section 3.3) cites from
  Delsarte–Goethals–Seidel; keep it here and say in one clause that it gives the symmetry used there.
- The E-pattern criterion (claim C113, `../../claims/C113.md`; review R124, `../../reviews/R124.md`) enters A.2 as a
  new statement after the criteria on the cosets of P: write it from the claim file. It is formalized only in part
  (the claim file and `drafts/completeness-decisions.md` say what Lean has): a dagger unless the printed statement
  is exactly a formalized theorem; say in the report which. Credit as R124 says (Ma; Arasu–Ma 2001 Thm 3.1).
- `rem:matower`, `prop:sc2` and the other items of the support audit's list for this appendix: follow the audit.

## Part 2 only

- Remark `rem:leungschmidtAB` is referred to from Section 6 as a Remark with that label: keep label and kind, make
  it short (Leung–Schmidt's paper is not on disk: frozen wording, "see").
- The orbit-counting criteria and the criteria on multipliers form A.5; Section 7 (`sections/multipliers.tex`) has
  Definition `def:forced`, Propositions `prop:ruleq`, `prop:forced` and Lemma `lem:pointmass` to refer to.
- A.6 refers to Section 8 (`sections/lines.tex`): Lemma `thm:ils`, equation `eq:linesum`, Theorem† `thm:lineblocks`,
  Definition `def:channel`, Result `res:tan`, Corollary `thm:tan`, Theorem `thm:signedam`, equation `eq:join`. The
  paragraph on joining channels of Section 8.2 may be extended here if the frozen "five joins" need it. In the join
  the contraction to V needs Corollary `thm:contracted`, not `thm:mcfarland` (carry file).
- The extension of the channel of order p to a non-cyclic group (claim C115, `../../claims/C115.md`, review R127:
  five cases, not formalized): one `propositiond` with its proof if the claim file's proof is complete, else one
  sentence; say which in the report.

## For the report

Every statement with what became of it (kind, label, dagger or not, and for each dagger what exactly is and is not
formalized); every "proved on paper" of the frozen text with its fate; everything removed that carries
information (counts by statement, credits to non-archival sources, Lean names for the index); published statements
quoted, with where you read them; what you would cut next if over budget.
