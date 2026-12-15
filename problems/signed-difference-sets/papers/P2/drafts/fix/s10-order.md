# Work order s10: Section 10, Application to Gordon's table

Write `sections/new/census.tex` (section number 10, `\label{sec:census}\label{sec:tables}`; title "Application to
Gordon's table"). Frozen text: `sections/census.tex` (all of it), and from `sections/constructions.tex` the last
subsection "The sets found" (lines 294–end): its paragraph on the new sets and the table
`\input{build/existence-methods}`. Budget: 2,300 words, strict (now about 5,400): about five pages with their
tables. This section has no proofs. It reports; the theory sections prove.

The table is the testbed of the methods, not the subject of the paper (the user's framing, Hd7): the opening says
what was applied to what and with what outcome, in three or four sentences.

## Numbers

EVERY number in this section is a macro generated from the data (`build/numbers.tex`, `build/census.tex`,
`build/sieve.tex`, `build/numbers_open.tex`, `build/existence.tex`, `build/crosstables.tex`, `build/figures.tex`).
Keep the macros of the frozen text; never type a count, also not one you read in the PDF. If a sentence needs a
number that has no macro, write it into the report (part 4) and leave the sentence out.

## Structure (St8)

10.1 The table and conventions (`sec:gordon-table`) · 10.2 Results by family (`sec:settling`; the family table and
Figure `figures/sieve`) · 10.3 The new signed difference sets (`\label{sec:setsfound}`: this label moves here from
Section 9 and is referred to from Sections 7 and 8; one paragraph and the table `build/existence-methods`) · 10.4
Corrections and comparison with version 2.0 (`sec:sources`, `sec:corrections`, `sec:state`) · 10.5 The cases not
settled here (`sec:open`, `sec:open-why`) · 10.6 Difference sets and weighing matrices (`sec:beyond`, `sec:dscw`).

Keep every `\label` of the frozen section that another file refers to (grep the other sections for `sec:open`,
`sec:state`, `sec:corrections`, `tab:state`, `tab:corrections`, `tab:opentypes`, `tab:smallest` and so on); a label
whose text leaves goes into the report with the places that refer to it.

## What goes where (decisions St7, St8, Mt3–Mt6, Cv15, Hd3, Hd4, Hd5)

- "How much the families overlap", "The flow", "Which tests to run first" (run-in heads over a few sentences):
  merged into 10.2 in two or three sentences, or out. Cost statements without timing data go (support audit U9).
- "Gordon's update", "Who was first", "The data file", the table of public sources (`tab:state` if that is the
  sources table; check): the priority account leaves the section. One sentence here says that other public sources
  exist and are compared in the tables appendix; the related-work paragraph of the Introduction names them. Put the
  full text into the report for the Introduction and the tables appendix (another writer takes the table).
- 10.5 uses the user's classes (Cv15, `drafts/review-decisions.md`): the cases "not settled here" are classed by
  the strongest public evidence: formal proof elsewhere, public computation, sketch, claimed without evidence, open
  in every source; only the last class is called open. Use the census macros for these classes (find them in
  `build/census.tex`). The types of the open cases, the smallest ones and the example stay, short.
- "Our searches" with its table and the kernel-time estimates: to the searches appendix (another writer). Here one
  sentence: on how many of these cases a search found no set (macro), see Appendix~\ref{app:searches}.
- "A worked case" (Mt5): keep the half page that says which hypothesis of each tool fails for the example; the log
  of search runs (node counts, seconds) goes. Heading: "An example: …" with its parameters.
- Remark `rem:localglobal`: three sentences in the text, no numbered remark (St7). The remark on Z7 × Z49 is already
  Proposition `rem:c7c49` in Section 8: refer to it.
- 10.6 frames difference sets and weighing matrices as special cases of signed difference sets (St7), cites Theorem
  `thm:cw195` (Section 4.2) and Lemma `rem:fold` (Section 2.3), and gives "Other tables: computational proofs" in
  three sentences with a pointer to the tables appendix for `tab:crosstables` (Mt6). The decided sentences on the
  divisible design graphs (review R125) and on RDS(469, n, 208, λ) are in the item list: use their decided wording.
  "A difference set with n = 1024": a conventional computer-assisted statement in two sentences ("an exhaustive
  computer search shows …", with the pointer to the searches appendix), or to the report if it cannot be said
  without the caveats of the frozen text.
- Result `res:onezero` is Proposition 3.6 now; the corrections table refers to it.
- 4ndrxxs' 21 cases will move into a sub-class "formal proof elsewhere, compiled here" once the census data is
  updated (review R130); the macros do not have it yet. Do not write about it; note in the report where the sentence
  will go.

## For the report

Everything removed that carries information, by destination (Introduction's related work; tables appendix;
searches appendix; open problems); the labels that left; numbers that have no macro; sentences of the frozen text
that state what was not done ("we have not …"; Vo5), collected for the limitations paragraph of Section 11.
