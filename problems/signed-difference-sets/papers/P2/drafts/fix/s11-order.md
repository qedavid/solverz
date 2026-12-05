# Work order s11: Section 11, The Lean formalization, and Section 12, Open problems

Write two files: `sections/new/method.tex` (section number 11, `\label{sec:method}`; title "The Lean
formalization") from `sections/method.tex`, and `sections/new/problems.tex` (section number 12,
`\label{sec:problems}`; title "Open problems") from `sections/problems.tex`. One report, `drafts/fix/s11-report.md`,
covers both; your item lists are `drafts/fix/items-s11.md` and `drafts/fix/items-s12.md`. Budgets, strict: 1,500
words for Section 11 (now 1,827), 350 for Section 12 (now 638). Neither section has proofs.

Check each file with `python drafts/fix/check_section.py sections/new/method.tex 11` and `… problems.tex 12`. In
Section 11 the check's rule on Lean names does not apply: this is the one section where Lean names, file names and
commands may stand (Cv33, Ap4); say so in the report.

## Section 11 (Mt9, Mt15, Cv12, Cv13, Cv16, Cv33, Vo5, Hd4, Hd5)

Readers: combinatorialists who do not know Lean, and people from formal verification who will look only at this
section. It is the trust anchor of the paper.

Structure: 11.1 The formal statement and the trusted base (keep the Lean definitions of a signed difference set and
of "has a signed difference set" as printed, and the axioms; Mt9) · 11.2 How a case is certified (`sec:method-case`;
keep the worked certificate, short) · 11.3 The size of the formalization and errors detected by the check · 11.4
Matching statements to table entries (`sec:method-keys`) · 11.5 Limitations · 11.6 Code and data availability
(from "Reproduction"; at the end of the fix pass it becomes unnumbered end matter).

- Every number is a macro (`build/method.tex`, `build/numbers.tex`): keep the macros, type no count.
- The conventions are stated once, here, and the Introduction will refer to them: (i) every numbered Theorem,
  Proposition, Lemma, Corollary and Result of the paper is formalized, except those marked with a dagger; a
  statement with a dagger settles no case of the table; (ii) the three kinds of claim (Cv13): formalized; computed
  by an exhaustive search; found by a heuristic search, which proves nothing if it finds no set. One short
  paragraph; "Three labels for what is only computed" shrinks into it.
- 11.5 Limitations collects, once, what the frozen paper says in many places was not done (Vo5): the sentences are
  in the frozen `method.tex`, and Section 10's and the other writers' reports list more; keep it to a short
  paragraph of facts. "We have no log of one build of the whole library from scratch" is a gap that the final build
  night closes: write the sentence with a macro-free placeholder NOTE in the report, not in the text.
- "Lean proves / checks / has" as the grammatical subject is fine in this section and nowhere else.
- The list of recorded computations: the evidence log's item 1 (`drafts/evidence-log.md`, "B2 list") gives the
  corrected wording.

## Section 12 (St12)

Open problems are mathematical questions, each a short paragraph ending in a question or a clear statement of what
is not known. Keep the mathematical ones of the frozen list (the review names items 1, 2, 3, 7, 8; check them
against the text) and reword them as questions. Tasks ("a Lean proof of …", "to compile …") leave: one sentence in
11.5 or the report. Add:

- the question whether the lemma of Ma and Schmidt for a non-cyclic Sylow p-subgroup holds for signed difference
  sets (the full text is in `drafts/fix/s04-report.md`, part 3; Example `ex:ma-noncyclic` in Section 4.2);
- the fixes decided for the problem on Lander's conjecture (item list: WP1.15, cite Gordon 2020 §4; the support
  audit's U1: "we know no later progress" is contradicted by our own review);
- the decided sentence on sets with a single coefficient −1, if the item list has its wording.

References to the old Section 6 "Field descent and multipliers" (`sec:family6`) now go to Section 6 (field descent,
`sec:family6`) or Section 7 (multipliers, `sec:multipliers`), whichever is meant.

## For the report

What left each section and where it should go; numbers without a macro; every task removed from the open problems.
