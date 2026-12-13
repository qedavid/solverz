# Final review of paper P2: instructions for Adrian's Claude

Thank you for helping. This file is an order for five independent reviews of one paper. Each review is one lane:
run each lane as its own agent (or its own session), so that no lane sees another's findings. Use the strongest
model you have at high effort. The reviews only report; nobody edits the paper.

## The paper

- **P2**, "signed difference sets": it settles 19,012 of the 22,325 cases open in version 2.0 of D. M. Gordon's table
  of signed difference sets, each by a Lean 4 theorem. The author is not a mathematician; the mathematics, proofs,
  Lean and text were produced with AI under his direction. The paper goes to Gordon on Monday.
- **The PDF to review:** `problems/signed-difference-sets/papers/P2/drafts/final-review/P2-review.pdf` (125 pages). You
  do not need to build anything (the build needs local tags and tools that a clone does not have).
- **Sources:** `problems/signed-difference-sets/papers/P2/main.tex`, `sections/*.tex`, `figures/*.tex`, `refs.bib`;
  generated tables are produced by the `*.py` generators there from `papers/P2/data/` and
  `problems/signed-difference-sets/instances.csv` (per case: `papers/P2/data/cases.tsv`).
- **Lean:** `problems/signed-difference-sets/lean/SignedDifferenceSets/` (read only; do not build it). Appendix D of
  the paper maps every numbered statement to its Lean theorem.
- **What earlier reviews found and what was decided:** `problems/signed-difference-sets/reviews/` (R137 to R159; index
  `_reviews.md`) and `problems/signed-difference-sets/papers/P2/drafts/review-decisions.md`. Read the index and the
  last blocks of the decisions first. Do not report again what is recorded there as fixed or decided; do report it if
  the fix is missing or wrong in the PDF.

## Rules for every lane

- Read-only, except your own output file and scripts (below). Edit no paper, data or Lean file.
- No Lean build, no paper build. Small scripts of your own (Python) for recounts are welcome.
- Papers of other authors are not in this repository. Where a lane needs one, use an open-access copy (arXiv, the
  author's page) and name the version you read; never run code from third-party files. List what you could not open
  as "not checked", do not guess.
- Report findings ranked: **wrong** (a false statement, a proof gap, a wrong number, citation or credit),
  **overclaimed** (says more than the proof, the Lean theorem or the source has), **unclear or unidiomatic** (a
  specialist would stumble or object), **minor**. Each finding: PDF page, file and line, the problem, why it
  matters, and a proposed fix in exact words where it is text. End with "Checked and found correct" (what you
  verified) and "Not covered".
- Plain English, short sentences, no em dashes.
- Output: one Markdown file per lane in `problems/signed-difference-sets/papers/P2/drafts/final-review/`, named as
  given below; scripts in a subfolder of the same name. Write the file as you go, and finish it before your context
  runs out.

## When all lanes are done

Commit only the folder `problems/signed-difference-sets/papers/P2/drafts/final-review/` on a new branch
`final-review-adrian` and push that branch (or open a pull request from a fork if you have no push access). Commit
message: `docs(signed-difference-sets): P2 final review, lanes 1 to 5`. Change nothing else.

---

## Lane 1: mathematics

Output: `lane1-mathematics.md`

```
You review the mathematics of paper P2 as a specialist in difference sets and character theory would (think of a
referee who knows the work of Turyn, Ma, Schmidt, Arasu, Pott, Leung-Ma-Schmidt). Read ADRIAN.md in the repository
root first and follow its rules.

Scope: Sections 2 to 9 in full; Appendix A by sample (at least every third statement, and every statement the
paper marks with a dagger). For each numbered statement and its proof: is the statement precise (all hypotheses
stated, quantifiers clear)? Does every step of the proof follow? Is anything used that was not proved or cited?
Is the statement stronger than what the proof shows? Recompute every numerical example and every explicitly printed
set with a script of your own (group ring product D D^(-1) = n + lambda G). Compare at least 30 statements with
their Lean theorems (Appendix D gives the names; read the Lean statement in lean/SignedDifferenceSets/): same
hypotheses, same conclusion, same generality.

Do not review wording, layout, credits or the counts of Section 10; other lanes do that.
```

## Lane 2: citations

Output: `lane2-citations.md`

```
You check every citation of paper P2. Read ADRIAN.md in the repository root first and follow its rules.

Scope: every \cite in main.tex, sections/*.tex, figures/*.tex and the generated tables (find them in the sources
and in the PDF), and every entry of refs.bib.

For each citation: (1) Does the cited work say what the sentence claims? Check the theorem, lemma, table or page
number given against the source where you can open it (arXiv or another open copy; name the version). (2) Is the
citation attached to the right sentence, with no copy-paste slip (wrong author, wrong year, a neighbouring entry's
key, a result attributed to the wrong paper)? (3) Is the bibliography entry right: authors, title, journal,
volume, pages, year, DOI or arXiv number? (4) Is anything cited in refs.bib but never used, or used but with a
"?" in the PDF? (5) Where the paper says a result is "also in", "in part in" or "first public in" another source,
is that description fair to the source?

Give a table of all citations you checked with verdict (confirmed / wrong / could not open), then the findings.
Sources you cannot open go under "not checked" with their keys; do not guess.
```

## Lane 3: the outsider's mistakes

Output: `lane3-outsider.md`

```
The author of paper P2 is not a mathematician; the text was written with AI. You read the paper as an experienced
mathematician in combinatorial design theory who notices what an insider would never write. Read ADRIAN.md in the
repository root first and follow its rules.

Scope: the whole PDF, front to back, for form and convention, not for proofs.

Report: terms used differently from the field or invented where a standard term exists; notation that departs
from the conventions of the literature (Pott's book, Beth-Jungnickel-Lenz, the papers of Arasu, Ma, Schmidt,
Gordon); statements labelled wrongly (a Theorem that is a remark, a Result that is ours); things explained that
every reader knows, and things used that are never explained; sentences that sound machine-written (empty
emphasis, lists of three, hedging, self-praise, repeated sentence patterns); claims of novelty or importance that
a specialist would smile at; the abstract, the Introduction and the "Use of AI" section read with the eyes of an
editor: is anything said there that would make an editor or Gordon distrust the paper, and is anything missing
that they would expect? Quote each passage and give the wording an insider would use.
```

## Lane 4: peer review

Output: `lane4-peer-review.md`

```
You are a referee for a good journal in combinatorics (design theory) and write a full referee report on paper
P2. Read ADRIAN.md in the repository root first and follow its rules. Write your report before you read any earlier
review in the repository; afterwards read reviews/R158.md (an earlier referee report) and mark each of your points
as new or known.

Read the whole PDF. Check the five results the Introduction highlights line by line, and any proof step that looks
wrong. Judge: Is it correct? What is new, and is the new part significant? Is the earlier work credited fairly
(He and Wu, Gordon, Johnson, Masselot, Gokanakonda, 4ndrxxs, the ProofXiv notes, the classical literature)? Is the
line between "a Lean theorem", "computed" and "claimed by others" kept everywhere? Is the paper organized and
written so that a specialist can use it? Is its length justified?

Report in the form of a referee report: a summary for the editor; an assessment (significance, correctness,
novelty and credit, presentation, length); major issues; minor issues; a recommendation for a journal (accept,
minor revision, major revision, reject); and separately: is it fit to send to Gordon as a preprint on Monday, and
what must change before that.
```

## Lane 5: numbers and consistency

Output: `lane5-numbers.md`

```
You check every number and every internal reference of paper P2. Read ADRIAN.md in the repository root first and
follow its rules.

Scope: the whole PDF against the data.

(1) Recount every number in the abstract, Section 1, Section 10, Section 11, Appendices B and C from the data with
scripts of your own: papers/P2/data/cases.tsv (one row per case: status, Lean name, first public record, the
claims of other sources), instances.csv, papers/P2/data/sieve.tsv, papers/P2/data/census/, papers/P2/data/open/.
The same number must appear the same everywhere it is printed; sums must add up (for example settled + verified +
not settled = the cases open in version 2.0; the rows of Tables 5 and 16). (2) Every cross-reference in the text
("Section x", "Table y", "Theorem z", "Appendix w") points to what the sentence says it is. (3) Every Lean name
printed in the paper and in Appendix D exists in lean/SignedDifferenceSets/ (search the sources), and for 40
statements chosen across all sections the Lean statement matches the printed one. (4) The defined terms are used
as defined everywhere: "settled here", "verified here", "not settled here", "open", "case", "first public
record", "computed", "not formalized", the dagger, the labels E and N. (5) Figures and tables: every caption says
what the figure or table shows; every table is mentioned in the text of its section.

Give the list of numbers you recounted with their values, then the findings.
```
