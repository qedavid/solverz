# Review: how paper P2 presents other recent sources against its own work

Target: paper P2 (`problems/signed-difference-sets/papers/P2`, `main.tex`, `sections/*.tex`, generated tables in
`papers/P2/build/*.tex`, `refs.bib`), PDF `papers/P2/build/main.pdf` built 2026-12-14 23:15 after the last source
change (23:12). Page numbers are PDF pages (`pdftotext -layout`). Read-only: nothing in the paper was edited.

Rule checked (`papers/P2/drafts/review-decisions.md`, last entry "Other sources, one home", 2026-12-15): the main text
speaks of our work; other recent sources (Johnson's dataset and preprints, Gokanakonda, Masselot, 4ndrxxs, the two
ProofXiv notes) appear only (a) at a statement where the paper uses or matches their result, one credit there, and
(b) in Section 10.4's Table 5; the comparison (who decides what, first records, evidence, dates, AI use, overlaps)
lives only in Appendix C.4 and Table 16, "This paper" first. The 1.4 sentence on Johnson's dataset leads with our
records and their priority. Refereed and classical work (He and Wu, Gordon) is out of scope.

Method: every mention of the six sources (names and citation keys `johnson-sds`, `johnson-p3`, `johnson-135`,
`johnson-p2b`, `johnson-method`, `gokanakonda`, `masselot`, `proofxiv-a`, `proofxiv-b`, `4ndrxxs`) and every
priority word ("first", "before", "earlier", "public first") was found by grep in the sources and generated tables
and located in the PDF text. Counts were recomputed from `papers/P2/data/cases.tsv` and
`papers/P2/zenodo/our-records.tsv` (scripts inline, Python, read-only).

Kinds: (a) credit at a statement we use or match; (b) Table 5 tier or evidence; (c) comparison, priority, overlap,
counts, dates or AI-use narrative; (d) other (context results, further results of others, conventions,
bibliography). Verdicts: KEEP, MOVE (to C.4/Table 16), CUT (repeats), REWORD.

## Findings, most serious first

### F1. Section 1.4 says formal certificates "were given before", which is false for three of the four sources (p. 6-7)

`sections/introduction.tex:160-162`: "Formal certificates for cases of the table were given before: SAT proofs with
DRAT certificates for groups of order up to 36 by Masselot, Lean proofs in the repository of 4ndrxxs and in
Johnson's dataset, and formal proofs in the two ProofXiv notes." By the paper's own bibliography and data, only
Masselot (12 August 2026) precedes our records (first ones 6 November 2026, 13,138 cases on 7 November). The
ProofXiv notes are dated 16 and 19 November, Johnson's dataset 25 November, the 4ndrxxs commit 28 November
(`refs.bib:610-692`; `data/cases.tsv`, column `first_public_date`). The sentence makes this paper look second, which
is what the rule is meant to prevent, and it is a comparison outside C.4. Verdict: MOVE to C.4 with the dates in
order (proposal P3 below); the sentence after it, "What this paper adds is one library ...", moves with it.

### F2. Section 10.3's novelty count for parameter sets leaves out the source that had most of them first, and says so only in a parenthesis (p. 66)

`sections/census.tex:39-41`: "For \exTriplesNew{} [141] of the \exTriples{} [146] parameter sets, no set with these
parameters on another group is in version 2.0 of Gordon's table or in the literature (Johnson's dataset not
counted)." Checked against the data:
- For 24 of the 141, a set of Johnson's dataset that this paper itself verifies in Lean (Table 5 tier "by sets of
  Johnson's dataset") lies on a group where we have none. Computed from `data/cases.tsv`: parameter sets of the
  cases with `census = ours`, `status = exists`, minus the five of `\exTriplesElsewhereList`, intersected with the
  parameter sets of the cases with `census = johnson`. No macro holds this 24.
- By the macros already in `build/existence.tex:74-83` (unused in the text), a set with these parameters was public
  first in Johnson's dataset for `\exTriplesFirstJohnson` = 110 of the 141, in Gokanakonda's preprint for 2, in a
  ProofXiv note for 1, and in our repository for `\exTriplesFirstOurs` = 28.
So the claim holds only because the source that most often came first is set aside, and the parenthesis says
neither how much it removes nor that Gokanakonda and the ProofXiv note also precede us on three of them. A reader
who knows Johnson's dataset (Gordon does) would read this as hiding the overlap. Verdict: REWORD in 10.3 to a claim
about version 2.0 only, MOVE the priority to C.4 with the existing macros (P3 (iii)).

Proposed 10.3 text (replacing census.tex:39-41 from "Table~\ref{tab:state} gives ..." to "(Johnson's dataset not
counted)."): "For \exTriplesNew{} of the \exTriples{} parameter sets, version~2.0 of Gordon's table has no set with
these parameters on any other group; Appendix~\ref{app:others} gives the first public records of these sets."

Alternative if the "literature" half must stay in 10.3: "... or in the literature other than Johnson's
dataset~\cite{johnson-sds}, which has one for \exTriplesJohnsonOther{} of them (Appendix~\ref{app:others})", with a
new macro `\exTriplesJohnsonOther` (= 24) from existence.py. This keeps a count of the overlap in the main text,
against the rule, but it is honest; the present parenthesis is not.

### F3. Section 1.1 dates all other sources before us and labels them "unrefereed", unlike He and Wu's preprint (p. 3)

`sections/introduction.tex:29-32`: "Since August 2026 several unrefereed public sources, most of them produced with
AI tools, have decided further cases: the datasets of Masselot and Johnson, the preprints of Gokanakonda and Johnson,
two notes on the ProofXiv platform and a GitHub repository." Three problems under the rule:
- "Since August 2026 ... further cases" puts every source in one block dated from Masselot's August deposit, so the
  reader takes them all to precede this paper; four of the six (ProofXiv, Johnson, 4ndrxxs) come after our first
  records. Chronology is comparison and belongs in C.4.
- AI use is comparison material (C.4 and the bibliography notes already give it per source). Stated here about
  others while this paper's own AI use appears only at the end of 1.4, it reads as a judgment.
- "Unrefereed" separates these sources from He and Wu, whose paper is also a preprint (`refs.bib:22-27`, "Preprint,
  arXiv:2608.22936"), and this paper is not refereed either.
Verdict: REWORD (keep one neutral sentence naming the sources, as an announcement of the overlap; see F11 and
decision D1):
"He and Wu~\cite{he-wu} decided most of the open cases of version~1.2 of the table; version~2.0 includes their
results. Other recent public sources also decide cases open in version~2.0: the datasets of Masselot~\cite{masselot}
and Johnson~\cite{johnson-sds}, the preprints of Gokanakonda~\cite{gokanakonda} and
Johnson~\cite{johnson-method,johnson-p3,johnson-135,johnson-p2b}, two notes on the ProofXiv
platform~\cite{proofxiv-a,proofxiv-b} and a GitHub repository~\cite{4ndrxxs}. Where a statement of this paper is
also in one of them, or is contained in a result there, we say so at the statement; Appendix~\ref{app:others}
compares them with this paper (Table~\ref{tab:state})."
Strict alternative (no names in 1.1): "Other recent public sources also decide cases open in version~2.0;
Appendix~\ref{app:others} lists them and compares them with this paper, and where a statement of this paper is also
in one of them, we say so at the statement."
Note: C.4 has no `\label` (`sections/tables.tex:73`, `\subsection{Other public sources}`); `app:others` is a
proposed new label.

### F4. Table 16: "This paper" is third, first records sit at the far right, and "Decides" counts bare claims (p. 114)

`sections/tables.tex:96-123`. Rows are in date order with "This paper" third (after Masselot and Gokanakonda), and the
first-record columns, where the proportions are, come last. "Decides" misleads at a glance:
- Johnson's row reads 21,383 against this paper's 19,012. Of the 21,383, `\johnsonClaim` = 3,004 are answers claimed
  with no public evidence, 1,078 rest on scripts not run here and 15 on written proofs not checked (`\johnsonReplay`,
  `\johnsonWritten`). With evidence of any kind: 18,379 (no macro). With evidence checked or compiled here beyond the
  cases settled here: 231 cases with his sets verified (`\johnsonCertified`) and 66 with his Lean proofs compiled
  (`\johnsonOpenLeanCompiled`), so 297 (recomputed from `data/cases.tsv`, column `claims`).
- Gokanakonda's row reads "Decides 2,968", but his preprint states a congruence theorem, not 2,966 answers; the
  count is this paper applying his Theorem 3.1 (the C.4 definition "proves a theorem whose hypotheses the case
  satisfies"). Fair, but not visible in the table itself.
- In the other sources' rows "Settled here" means "also settled here"; read quickly it says the source settled them.
Checked: the First record columns add up, cases 5 + 2,966 + 13,834 + 10 + 5 + 2,156 + 36 = 19,012 = `\ourRows`, sets
0 + 2 + 51 + 10 + 0 + 394 + 0 = 457 = `\ourExists`; Johnson's row 18,997 + 252 + 2,134 = 21,383, evidence
701 + 16,585 + 1,078 + 15 + 3,004 = 21,383. Verdict: KEEP in its home, restructure (proposal P1).

### F5. Table 15's "In this paper" column and C.3 carry priority statements (pp. 110-112)

Generated `build/existence-credits.tex` (from `data/existence/credits.tsv` by `existence.py`), third column:
- l.15 (363,122,1): "the set was public first in Johnson's dataset [56]; we found it by an orbit search and have not
  tested whether it is the set of this construction"
- l.17 (100,27,2), (144,38,2), (147,50,1): "...; the sets were public first in Johnson's dataset [56]"
- l.29 (64,46,30) in Z_2^6: "the set was public first in Gokanakonda's preprint [33]"
- l.31 (64,18,2) in Z_2^6: "Theorem 9.7(a) for every semiregular R; the set was public first in Gokanakonda's
  preprint [33]"
- l.39 (324,137,56): "...; the set was public first in Johnson's dataset [56]; ..."
- l.43 (343,99,1), (343,100,2): "...; the sets on Z_7^3 were public first in Johnson's dataset [56]"
- l.47 (243,121,40): "...; first public record of sets for these cases: [56]"
And `sections/tables.tex:65-67` (C.3): "on Z_2^6 Gokanakonda's families [33] gave them before."
These are credit lines that state priority, which the rule sends to Table 16. Dropping the priority must not leave
"the set" listed as our addition without the other source, which would overclaim. Verdict: REWORD to a neutral
credit, and add one line to the table's note:
- l.15: "an orbit search found the set, also in Johnson's dataset~\cite{johnson-sds}; we have not tested whether it is
  the set of this construction"
- l.17: "the family for $c\neq3$ (no source found, not stated as a theorem here); the sets are also in Johnson's
  dataset~\cite{johnson-sds}"
- l.29: "the Lean check; the set is Gokanakonda's~\cite[Thm.~2.4]{gokanakonda}"
- l.31: "Theorem~\ref{thm:rdscomb}(a) for every semiregular $R$; the set is Gokanakonda's~\cite[Thm.~2.2]{gokanakonda}"
- l.39: "the step to this group, $\mathbb{Z}_3^2\times\mathbb{Z}_6^2$, and the set, also in Johnson's
  dataset~\cite{johnson-sds}; He and Wu use the step $P-[0]$ in the proof of~\cite[Thm.~5.3]{he-wu}"
- l.43: "the sets on $\mathbb{Z}_7\times\mathbb{Z}_{49}$ (orbit search) and their transfer; the sets on
  $\mathbb{Z}_7^3$ are also in Johnson's dataset~\cite{johnson-sds}"
- l.47: "the building sets and the sets (Example~\ref{ex:twins}); sets for these cases are also in Johnson's
  dataset~\cite{johnson-sds}"
- table note (after "Lean checks every set."): "Where a set is also in another source, Table~\ref{tab:state} and
  \texttt{papers/P2/data/cases.tsv} give which record was public first."
- C.3, tables.tex:65-67: CUT "on $\mathbb{Z}_2^6$ Gokanakonda's families~\cite{gokanakonda} gave them before"; the
  credit is already at Theorem 9.7 (constructions.tex:228-231) and in Table 15's rows. If the sentence stays, end it
  "...; on $\mathbb{Z}_2^6$ they are also Gokanakonda's~\cite{gokanakonda}."
(These rows are generated: the change goes into `data/existence/credits.tsv`, not the .tex.)

### F6. "Our records from 7 November 2026" does not match the paper's own data

The planned 1.4 wording takes 7 November 2026 as the start of our public records. `data/cases.tsv` dates the first
record of 5 cases settled here, all marked `ours`, to 2026-11-06 (N220, N221, N223, N224, all
`johnson:none:lean`; and N35840, a set), and `zenodo/our-records.tsv` has pushes dated 2026-11-05 (6 rows) and
2026-11-06 (12 rows). Of the 13,834 cases with our first record: 13,138 dated 7 November, 680 on 19 November,
11 on 30 November, 5 on 6 November. The same 13,138 / 5 split holds inside the 13,821 of Johnson's overlap
(13,138 + 678 + 5). So "public from 7 November" as a start date is off by one day for 5 cases and 1 set, unless the
repository only became visible on 7 November, in which case `zenodo/ours.py` (it dates by push, from the reflog)
dates those records a day early. Verdict: the 1.4 sentence says "since November 2026, most of them since
7 November" (existing macros only), or the dates are reconciled first; decision D7.

### F7. Table 8 lists others' evidence outside Table 5, and "Claimed by" undersells two compiled Lean proofs (p. 70)

`build/tab-smallest-open.tex` (written by `census.py:340`), column "Claimed by": 13 rows "[56]: none, no public
evidence", 2 rows "[56]: none, Lean". The two Lean rows, (71,50,5) and (71,51,21) in Z_71, are cases whose Lean
proof of nonexistence in Johnson's dataset this paper compiled (`data/cases.tsv`, N912 and N915, `compiled_here =
johnson:R131`; Table 5 tier "a formal proof of nonexistence in another source, compiled here"). Under "Claimed by"
they read like unsupported claims. Under the strict rule the column is (b) material outside Table 5; deleting it
would hide that the smallest "not settled here" cases include two with a formal proof compiled here. Verdict:
KEEP the column (decision D3) and REWORD: header "Other sources"; entries "Johnson~\cite{johnson-sds}: none, formal
proof compiled here" and "Johnson~\cite{johnson-sds}: none, claimed without public evidence" (the Table 5 tier
words). The PDF text shows each entry twice per row; that may be only a `pdftotext` artifact, worth a look at the PDF.

(Checked on the page image at 70 dpi: no duplicated entries in the PDF; the doubling is a `pdftotext` artifact.)

### F8. The same credit is given more than once ("one credit, at the statement")

- Johnson's Theorem 7.11 contains Corollary 7.12, Proposition 7.13 and the last statement of Theorem 7.10, said three
  times: `multipliers.tex:387-389` (p. 45), `:413-414` (p. 46, with the reason) and `:460-461` (p. 46). Keep 413-414;
  CUT in 387-389 "Corollary~\ref{thm:defectmult} and Proposition~\ref{rem:ramified} below are special cases of it, with
  shorter proofs from Lemma~\ref{lem:pointmass}" down to "This is Johnson's theorem, the general statement of this
  section." and CUT in 458-461 "and Corollary~\ref{thm:defectmult}, Proposition~\ref{rem:ramified} and the last
  statement of Theorem~\ref{thm:ramified} are special cases of his Theorem~\ref{thm:johnsonA}; see
  also~\cite{johnson-sds}" (the sentence then ends after "Lemma~7.2(L)]{johnson-p3}").
- The case i = j of the slice theorem "is also in [1]": `primeonce.tex:160-161` (p. 30) and again `:212-213` (p. 31,
  "a case that is also in~\cite{4ndrxxs}"). CUT the second clause.
- Johnson's moment conditions [55, Thms. 4.2-4.4]: `characters.tex:470-472` (p. 24) and `technical.tex:215` (p. 81,
  Thm. 4.4). See F9.
- Johnson's [55, Cor. 8.7]: `multipliers.tex:61-62` (p. 39) and `technical.tex:912-913` (p. 93). See F9.
- Johnson's example G - 2E in Z_13 [55, Ex. 7.5(ii)] is cited at `multipliers.tex:193` (p. 41) and again at
  `:232-233` (p. 42) with "see~\cite[Ex.~7.5(ii)]{johnson-p3}"; the sentence at 232 is a second statement (the
  multiplier conjecture), so KEEP it but drop the repeated citation.
- Gokanakonda's Theorem 3.1 at Corollary 4.2 (`characters.tex:43-44`) and again in Table 1 (`introduction.tex:75`,
  "(for H = G, j = 1, in [33])"). Decided as F11 on 2026-12-12; under the new rule it is a second credit. KEEP is
  defensible (Table 1 presents the transfer as ours, so the qualifier prevents an overclaim); decision D6.

Correction to F8, first bullet (clearer): KEEP 387-389 (the lead-in naming the theorem; its "with shorter proofs"
is about our proofs) and 413-414 (the reason); CUT only the third statement at 460-461, as quoted above.

### F9. Further results of Johnson that the paper neither uses nor matches (kind d)

The rule admits a source only where the paper uses or matches its result. These sentences describe further results
of Johnson's preprint [55] that no statement here uses, matches or is contained in:
- `counting.tex:105-107` (p. 13): "Johnson draws further conditions from $G-D$ modulo $4$: ... [55, Prop. 6.2] ...
  [55, Lemma 6.4, Prop. 6.5, Thm. 6.6]." CUT.
- `characters.tex:311` (p. 20): ", with a further inequality for $s$ at each level~\cite[Prop.~3.5]{johnson-p3}". CUT
  the clause (the rest of the sentence, his Lemma 3.2 / Thm. 3.3 containing ours, is (a), KEEP).
- `characters.tex:470-472` (p. 24): "In the setting~(M) with $c<p^b$, ... he derives a lower bound for the number of
  zeros, bounds for the support and a system of moment conditions~\cite[Thms.~4.2--4.4]{johnson-p3}." CUT.
- `technical.tex:215` (p. 81): "For $c<p^b$ see also Johnson's system of moment conditions~\cite[Thm.~4.4]{johnson-p3}."
  CUT.
- `multipliers.tex:423-425` (p. 46): "His divisibility lemma gives further divisors ... \cite[Lemma~7.2(I), (M)] ...
  and a test that uses the symmetries of $W/B$ is~\cite[Prop.~7.6]{johnson-p3}." CUT (Prop. 7.6(iii) stays credited
  at multipliers.tex:99-100, where it matches Lemma 7.x(b)).
- `lines.tex:37-39` (p. 49): "Johnson~\cite[Prop.~10.2]{johnson-p3} adds relations modulo $p$ ... by a computer
  search~\cite[Comp.~10.3]{johnson-p3}." CUT.
- `technical.tex:912-913` (p. 93): "A different finite system on such quotients is Johnson's~\cite[Cor.~8.7]{johnson-p3}."
  CUT (Cor. 8.7 stays in multipliers.tex:61-62).
- `primeonce.tex:86-88` (p. 29): "No signed difference set with p || n, p | v and v > p is known, and by [1] there is
  none with n/p <= 30. For n = p, Johnson [55, Thm. 9.1] shows that v = p and that D is, up to sign and translation,
  the Legendre symbol modulo p." Context, not a statement. The 4ndrxxs bound tells the reader the subsection's
  hypotheses may be empty for small n: KEEP (decision D5). The Johnson sentence repeats the credit at
  `fielddescent.tex:220-221` (p. 37), where it attaches to a statement: CUT here.
Not in this list, because Johnson's result contains or extends a statement here and so is a match (KEEP):
characters.tex:310, :350-351, :392; multipliers.tex:58-62 (may be shortened), :420-423 (how our form of his theorem
differs from his); primeonce.tex:265-269; technical.tex:775-777, :886-888, :910-912.
If the author prefers the strict reading (only "uses or matches"), these KEEPs stand; if he wants none of Johnson's
further results at all, the CUT list above is complete for this paper.

### F10. Smaller priority words and comparisons outside C.4

- `census.tex:47-48` (p. 66, Example 10.1): "(a case that Masselot's dataset~\cite{masselot} decided first and
  version~2.0 also decides, so not among the \ourExists{} cases)". REWORD: "(a case that Masselot's
  dataset~\cite{masselot} and version~2.0 decide, so not among the \ourExists{} cases)".
- `technical.tex:777` (p. 91): "it first appeared in his dataset~\cite{johnson-sds}." REWORD: "see
  also~\cite{johnson-sds}." (placed after "...cosets of $\mathbb{Z}_3^2$").
- `census.tex:125-126` (p. 68): "Johnson's dataset gives an answer for \openSearchExhJohnsonNone{} [519] of these
  \openSearchExh{} [532] cases with label E or E$'$, each time that no set exists." An agreement count with one
  source, outside Table 5. MOVE to C.4 (P3 (iv)).
- `census.tex:116-117` (p. 68): "..., not checked by a person, as the preprint states." Provenance already in C.4 and
  in the note of `johnson-135` (`refs.bib:650-656`). CUT.
- `census.tex:38-39` (p. 66): "Table~\ref{tab:state} gives the first public record of these sets by source." A pointer;
  folded into the F2 rewording.

## Map of every mention (paths under `problems/signed-difference-sets/papers/P2/`)

Citation numbers in the PDF: [1] 4ndrxxs, [33] Gokanakonda, [54] Johnson method, [55] Johnson P3, [56] Johnson's
dataset, [57] Johnson 135, [58] Johnson P2b, [71] Masselot, [79] ProofXiv a, [80] ProofXiv b.

| # | p. | file:line | text (short) | kind | verdict |
|---|---|---|---|---|---|
| M1 | 1 | sections/abstract.tex:3-5 | "For 13,834 ... and 51 of the sets no earlier public answer is known to us. We also verify the answers of other sources for 252 further cases." | our priority, (b) | KEEP |
| M2 | 3 | introduction.tex:23 | "we credit a settled case to whoever stated its answer in public first (Table 16)" | credit policy, pointer | KEEP |
| M3 | 3 | introduction.tex:28-35 | "Since August 2026 several unrefereed public sources, most of them produced with AI tools, have decided further cases: ..." + Table 16 pointer | (c) | REWORD (F3) |
| M4 | 5 | introduction.tex:75 | Table 1: "Turyn's congruence (for H = G, j = 1, in [33])" | (a), 2nd credit | KEEP, D6 |
| M5 | 5 | introduction.tex:102 | Table 1, New: "Slice congruences ... (in part in [1])" | (a) | KEEP (a "New" row needs it) |
| M6 | 6-7 | introduction.tex:160-162 | "Formal certificates ... were given before: Masselot, 4ndrxxs, Johnson's dataset, ProofXiv" | (c), wrong order | MOVE (F1, P3) |
| M7 | 7 | introduction.tex:162-165 | "Johnson's dataset decides 18,997 ... 16,519 ... Lean proofs; our public records of 13,821 ... are earlier (Table 16). What this paper adds ..." | (c), the allowed 1.4 sentence | REWORD (P2) |
| M8 | 7 | preliminaries.tex:9 | "Johnson's Theorem 7.11 is a Theorem with its author in the heading" | (d) convention | KEEP |
| M9 | 12 | counting.tex:34-36 | "[80, Thm. 1]; parity step [79, Lemma 2.2(3)]; d = 2 is [79, Prop. 5.1]" | (a) | KEEP |
| M10 | 13 | counting.tex:105 | "It is also in Johnson's dataset [56]." | (a) | KEEP |
| M11 | 13 | counting.tex:105-107 | "Johnson draws further conditions from G - D modulo 4 ..." | (d) | CUT (F9) |
| M12 | 15 | characters.tex:43-44 | "For H = G and j = 1 the congruence is Gokanakonda's [33, Thm. 3.1]" | (a) | KEEP |
| M13 | 18 | characters.tex:190 | "the form of the contraction is also in Johnson's dataset [56]" | (a) | KEEP |
| M14 | 20 | characters.tex:310-311 | "Johnson [55, Lemma 3.2, Thm. 3.3] carries (a) and (b) to every level ..., with a further inequality ... [55, Prop. 3.5]" | (a) + (d) | KEEP, CUT last clause |
| M15 | 21 | characters.tex:350-351 | "Johnson [55, Thm. 3.3] extends Proposition 4.13 and Corollary 4.14 ..." | (a) | KEEP |
| M16 | 22 | characters.tex:392-393 | "For (a) see also Johnson [58, Thm. 6.6], ... one direction of an equivalence" | (a) | KEEP |
| M17 | 24 | characters.tex:469-470 | "the case n = p^2r of Johnson's [55, Lemma 4.1]; see also [56]" | (a) | KEEP |
| M18 | 24 | characters.tex:470-472 | "he derives a lower bound ... moment conditions [55, Thms. 4.2-4.4]" | (d) | CUT |
| M19 | 29 | primeonce.tex:86-88 | "by [1] there is none with n/p <= 30. For n = p, Johnson [55, Thm. 9.1] ..." | (d) context | KEEP 4ndrxxs, CUT Johnson (D5) |
| M20 | 30 | primeonce.tex:160-161 | "the case i = j, f = 0 of Theorem 5.x is also in [1]" | (a) | KEEP |
| M21 | 31 | primeonce.tex:192-194 | "By [1], ... p < w and p^2 < 2n; this contains Corollary ..." | (a) | KEEP |
| M22 | 31 | primeonce.tex:212-213 | "a case that is also in [1]" | (a) repeat of M20 | CUT |
| M23 | 32-33 | primeonce.tex:264-269 | "[1] multiplier theorem ...; part (a) is also in Johnson [55, Prop. 8.6] ... [56]. His proposition allows ..." | (a) | KEEP |
| M24 | 37 | fielddescent.tex:219-221 | "case n = p of the bound p^2 < 2n of [1]. Johnson [55, Thm. 9.1] shows more ..." | (a) | KEEP |
| M25 | 39 | multipliers.tex:58-62 | "Johnson [55, Thm. 8.2] extends it to a quotient H = H_r x H_u ...; see also [Props. 8.5, 8.6, Cor. 8.7]" | (a) | KEEP (may shorten) |
| M26 | 39 | multipliers.tex:99-100 | "Its analogue for D itself is Johnson's [55, Thm. 7.4(c), Prop. 7.6(iii)]; see also [56]" | (a) | KEEP |
| M27 | 41 | multipliers.tex:193-196 | "An example ... is Johnson's [55, Ex. 7.5(ii)]: ... G - 2E" | (a) used | KEEP |
| M28 | 42 | multipliers.tex:232-233 | "Johnson's set G - 2E ... is a smaller counterexample ...; see [55, Ex. 7.5(ii)]" | (a) | KEEP, drop repeated cite |
| M29 | 45 | multipliers.tex:387-389 | "This is Johnson's theorem, the general statement of this section; Corollary 7.12 and Proposition 7.13 below are special cases" | (a) | KEEP |
| M30 | 45 | multipliers.tex:391 | heading "Theorem 7.11 (Johnson [56]; [55, Thm. 7.4(a)])" | (a) | KEEP |
| M31 | 46 | multipliers.tex:413-414 | "Theorem 7.11 contains Corollary 7.12 and Proposition 7.13 ... since ..." | (a) | KEEP |
| M32 | 46 | multipliers.tex:420-423 | "Johnson states the theorem for every positive integer B ... two further clauses" | (a) form differs | KEEP |
| M33 | 46 | multipliers.tex:423-425 | "His divisibility lemma gives further divisors ... Prop. 7.6" | (d) | CUT |
| M34 | 46 | multipliers.tex:458-461 | "Lemma 7.9 is a weaker form of Johnson's ...; Thm. 7.10 ... his Lemma 7.2(L); and Cor. 7.12, Prop. 7.13 ... special cases of his Theorem 7.11; see also [56]" | (a) + repeat | KEEP first two clauses, CUT third (F8) |
| M35 | 49 | lines.tex:37-39 | "Johnson [55, Prop. 10.2] adds relations modulo p ... computer search [55, Comp. 10.3]" | (d) | CUT |
| M36 | 59 | constructions.tex:108-109 | "The criterion and the transfer of (c) are also in Johnson [58, Thm. 2.5, Cor. 2.6]" | (a) | KEEP |
| M37 | 60 | constructions.tex:150 | "(64,46,30), is in [33, Thm. 2.4]" | (a) | KEEP |
| M38 | 61 | constructions.tex:228-231 | "the two sets of (a) are in [33, Thms. 2.2 and 2.4]. At m = 4 ... also in the ProofXiv note [79]" | (a) | KEEP |
| M39 | 62 | constructions.tex:286-287 | "See also Johnson [58, Thm. 6.6], who states (a) as an equivalence" | (a) | KEEP |
| M40 | 66 | census.tex:38-41 | "Table 16 gives the first public record of these sets by source. For 141 of the 146 ... (Johnson's dataset not counted)" | (c) | REWORD + MOVE (F2) |
| M41 | 66 | census.tex:47-48 | "(a case that Masselot's dataset [71] decided first and version 2.0 also decides ...)" | (a) with priority word | REWORD (F10) |
| M42 | 67 | census.tex:63-66 | "Table 16 in Appendix C gives it by source. For the evidence of other sources ... we record its kind and do not vouch for it." | (b) | KEEP |
| M43 | 68 | census.tex:72-81 | Table 5 rows: "by sets of Johnson's dataset [56]", "a formal proof ... in another source, compiled here", script, written proof, claimed | (b) | KEEP |
| M44 | 67 | census.tex:91-93 | "We verify these results formally, as we do Johnson's sets; for several of his sets his preprint [58] gives the construction" | (b) | KEEP |
| M45 | 68 | census.tex:114-117 | "The formal proofs of other sources we compiled ... written proofs ... Johnson's preprint [57, Thms. A-D] ..., not checked by a person, as the preprint states" | (b) + provenance | KEEP, CUT last clause |
| M46 | 68 | census.tex:117-119 | "all 386 cases not settled here with v < 200 are claimed as decided in [56]" | (b) | KEEP |
| M47 | 68 | census.tex:125-126 | "Johnson's dataset gives an answer for 519 of these 532 cases ..., each time that no set exists" | (c) agreement | MOVE (P3 (iv)) |
| M48 | 70 | build/tab-smallest-open.tex (census.py:340) | Table 8 column "Claimed by": 13 x "[56]: none, no public evidence", 2 x "[56]: none, Lean" | (b) outside Table 5 | KEEP + REWORD (F7, D3) |
| M49 | 75 | method.tex:119 | "(198,150,50) ..., which Theorem 7.11 decides only together with an orbit search that is not formalized" | (a) | KEEP |
| M50 | 75 | method.tex:125-128 | "another source has a formal proof, and we compiled it ...; Johnson's ...; 4ndrxxs ...; We have not run the scripts of other sources." | (b) | KEEP |
| M51 | 76 | problems.tex:12-13 | "Johnson's dataset [56] claims, without public evidence, that the first and the last have none." | (d) | KEEP (D4) |
| M52 | 77 | technical.tex:31-32 | "the conclusion is in [80, Cor. 2]" | (a) | KEEP |
| M53 | 81 | technical.tex:215 | "For c < p^b see also Johnson's system of moment conditions [55, Thm. 4.4]." | (d), repeat | CUT |
| M54 | 91 | technical.tex:775-777 | "Johnson [55, Thm. 5.1] proves 6|s| + k <= 3v + 4 lambda ...; it first appeared in his dataset [56]." | (a) with priority word | KEEP, REWORD (F10) |
| M55 | 93 | technical.tex:886-888 | "The theorem is also in Johnson [55, Thm. 8.2], as the case of the quotient Z_p x Z_r; see also [56]." | (a) | KEEP |
| M56 | 93 | technical.tex:910-912 | "this is Johnson's [55, Lemma 8.1, Thm. 8.2(a)]; see also [56]" | (a) | KEEP |
| M57 | 93 | technical.tex:912-913 | "A different finite system on such quotients is Johnson's [55, Cor. 8.7]." | (d) | CUT |
| M58 | 103 | tables.tex:45-46 | "rules out none of the 651 cases with a set in our copy of the table (Johnson's 231 sets not among them)" | (d) scope note | KEEP |
| M59 | 105 | build/reach.tex:74 | Table 13 row "Johnson's theorem, Thm. 7.11" | (a) | KEEP |
| M60 | 110 | tables.tex:65-67 | "Theorem 9.7(a) gives by construction the (64,18,2) sets of the ProofXiv note [79] ...; on Z_2^6 Gokanakonda's families [33] gave them before." | (a) + (c) | CUT or REWORD (F5) |
| M61 | 110-112 | build/existence-credits.tex:15,17,23,27,29,31 | Table 15, Construction column: Johnson [58, Thm. 3.6] (three rows; at (75,26,1) "a set that he reports as not equivalent to ours [58, Rem. 3.7]"), ProofXiv [79, Prop. 4.6], Gokanakonda [33, Thms. 2.2, 2.4] | (a) | KEEP |
| M62 | 110-112 | build/existence-credits.tex:15,17,29,31,39,43,47 | Table 15, "In this paper": "the set was public first in Johnson's dataset / Gokanakonda's preprint"; "first public record of sets for these cases: [56]" | (c) in a credit | REWORD (F5) |
| M63 | 113 | tables.tex:73-94 | C.4 text: definitions, first record, agreement, coverage, AI use, Johnson's method preprint and constructions | home | KEEP, add P3 |
| M64 | 114 | tables.tex:96-123 | Table 16 | home | KEEP, restructure (P1) |
| M65 | 117 | sections/appendix.tex:91 | Appendix D row of Theorem 7.11 (Lean names `JohnsonA...`) | (a) | KEEP |
| M66 | 121-126 | refs.bib:610-692 | bibliography notes: versions, dates, AI use, "version 1.2 is the version counted" | (d) bibliographic | KEEP |

No mention in: figures/*.tex, sections/searches.tex, sections/ai.tex (Use of AI, Acknowledgements, Availability),
the other generated tables (build/existence-methods.tex, existence-nonmult.tex, existence-triples.tex).
Out of scope but of the same kind: `census.tex:22-23` (p. 65) "For 60 of the 124 our repository was the first public
record" (against Gordon's version 2.0) is a priority statement in the main text.

## Proposals

### P1. Table 16 (`sections/tables.tex:96-123`)

Order: "This paper" first, then the other sources by the date of their first record (which is also the order of
priority): Masselot, Gokanakonda, ProofXiv note [79], ProofXiv note [80], Johnson, 4ndrxxs. First-record columns
move to the left, next to the source; a "claimed only" column takes the bare claims out of "Decides" at a glance; a
total row shows the shares. Every count is an existing macro:

```
Source (first record)            | First record  | Decides | claimed | Also    | Verified | Not settled | Evidence
                                 | Cases | Sets  |         | only    | settled | here     | here        |
This paper (6 Nov 2026)          | \oursFirst | \oursSetsFirst | \ourRows | 0 | \ourRows | -- | -- | formal proofs (Lean)
Masselot (12 Aug 2026)           | \masselotFirst | \masselotSetsFirst | \masselotDecides | \masselotClaim | \masselotOverlap | \masselotVerified | \masselotNotSettled | searches and SAT proofs (\masselotComputed)
Gokanakonda (13 Sep 2026)        | \gokanakondaFirst | ...SetsFirst | ...Decides | ...Claim | ...Overlap | ... | ... | a theorem with proof, applied here (\gokanakondaPaper); sets, checked here (\gokanakondaSetVerified)
ProofXiv note [79] (16 Nov 2026) | \proofxivAFirst | ... (same pattern)
ProofXiv note [80] (19 Nov 2026) | \proofxivBFirst | ...
Johnson (25 Nov 2026)            | \johnsonFirst | \johnsonSetsFirst | \johnsonDecides | \johnsonClaim | \johnsonOverlap | \johnsonVerified | \johnsonNotSettled | as now, without the "claimed" item
4ndrxxs (28 Nov 2026)            | \fourndrxxsFirst | ...
---------------------------------
All sources                      | \ourRows | \ourExists | (blank)
```

Rendered: This paper 13,834 / 51; Masselot 5 / 0; Gokanakonda 2,966 / 2; ProofXiv 10 / 10 and 5 / 0; Johnson
2,156 / 394, decides 21,383 of which 3,004 claimed only; 4ndrxxs 36 / 0; total 19,012 / 457.

Dates: no macro exists. Either type them as the bibliography does, or (better, since they are data) add macros to
`census.py`: per source, the earliest `first_public_date` among the cases where it is the first record (from
`data/cases.tsv`: ours 2026-11-06, masselot 2026-08-12, gokanakonda 2026-09-13, proofxiv-a 2026-11-16, proofxiv-b
2026-11-19, johnson 2026-11-25, 4ndrxxs 2026-11-28). If "7 November" is kept for this paper, F6 applies.

Does "Decides" mislead? Yes, for Johnson's row: 3,004 of its 21,383 (about 14%) are answers without public evidence,
and only 297 of the 2,386 cases it decides beyond the cases settled here (2,134 not settled + 252 verified) carry
evidence checked or compiled here; "21,383" next to "19,012" suggests a larger body of decided cases than the
evidence supports. The "claimed only" column fixes the glance; the Evidence column keeps the detail. For Gokanakonda
the count is ours (his theorem applied to the cases), which "applied here" says.

Proposed caption: "First public records of the answers for the \ourRows{} cases settled here, and the cases open in
version~2.0 of Gordon's table that each public source decides. \emph{First record}: the cases settled here, and the
sets among them, for which the source holds the earliest public statement of the answer known to us, and the date of
its first such record. \emph{Decides}: the cases for which the source states an answer or proves a theorem whose
hypotheses the case satisfies, with any evidence or none; \emph{claimed only}: those with no public evidence. The
next three columns split Decides as in Table~\ref{tab:tiers}. This paper first, then the other sources by date."

Correction to F4 and P1: of the 2,386 cases Johnson decides beyond the cases settled here, his evidence is checked or
compiled here for 315, not 297: 231 + 18 sets checked (the 18 are cases that published results decide, where his
set was checked too) and 66 Lean proofs compiled (recomputed from `data/cases.tsv`, columns `claims` and
`compiled_here`). No macro holds 315 or 2,386.

### P2. Section 1.4, second paragraph (replaces `sections/introduction.tex:160-166`)

Recommended, existing macros only (\oursFirst = 13,834, \ourRows = 19,012, \oursSetsFirst = 51, \ourExists = 457,
\johnsonOverlap = 18,997, \johnsonOverlapLean = 16,519, \johnsonOverlapOursFirst = 13,821, \johnsonFirst = 2,156,
all in `build/census.tex` or `build/numbers.tex`):

"Our answers have been public in our repository since November 2026, most of them since 7 November. For
\oursFirst{} of the \ourRows{} cases settled here, and for \oursSetsFirst{} of the \ourExists{} sets, our record is,
as far as we know, the first public statement of the answer. Johnson's dataset~\cite{johnson-sds}, public from
25 November 2026, decides \johnsonOverlap{} of the cases settled here, \johnsonOverlapLean{} of them with Lean proofs;
our record is earlier for \johnsonOverlapOursFirst{} of them, and his for \johnsonFirst{}.
Appendix~\ref{app:others} compares every public source with this paper. The paper was produced with AI tools under
the author's direction (Use of AI)."

Notes on the wording:
- "Our answers have been public ... most of them since 7 November" is true by `zenodo/our-records.tsv` (first pushes
  5 and 6 November, 16,199 rows on 7 November) and avoids F6. With a new macro (13,138, the cases settled here whose
  first record is ours and dated 2026-11-07) the sentence can be exact: "... the first public statement of the
  answer, \oursFirstSevenNov{} of them on 7 November 2026."
- Not "as Lean theorems": C.4 dates our record by "the table of cases or a Lean theorem", whichever came first.
- "and his for \johnsonFirst{}" (D9): without it the sentence leads with our priority and is silent on his; with it,
  a reader sees both sides and need not suspect a gap. The remaining 3,020 of the 18,997 were first in other sources
  (Gokanakonda 2,966); no macro, and not needed here.
- Including the sets (51 of 457) is deliberate: on sets Johnson's dataset was first for 394 of 457. Leaving the sets
  out of a sentence that leads with priority would be the one place this paragraph could be read as selective.
- The removed sentences ("Formal certificates ... were given before ...", "What this paper adds is one library ...")
  go to C.4 (P3 (i)); the 1.4 first paragraph already says each criterion is proved once in Lean.

### P3. What C.4 must say after the moves (`sections/tables.tex:73-94`, add `\label{app:others}`)

(i) From 1.4 (F1), with the order right: "Our public records begin in November 2026, most of them on 7 November.
Masselot's dataset (12 August 2026) and Gokanakonda's preprint (13 September 2026) are earlier; the ProofXiv notes
(16 and 19 November 2026), Johnson's dataset (25 November 2026; his preprints 4 December 2026) and the repository of
4ndrxxs (28 November 2026) are later. Formal certificates for cases of the table are also in them: SAT proofs with
DRAT certificates for groups of order up to $36$ in Masselot's dataset, formal proofs in the two ProofXiv notes, and
Lean proofs in Johnson's dataset and in the repository of 4ndrxxs. What this paper adds to them is one library that
proves each criterion once and applies it to all the cases it settles."

(ii) AI use, made symmetric (append to the existing sentence at tables.tex:86-89): "...; this paper, too, was
produced with AI tools (Use of AI)." If "not refereed" is moved out of 1.1, it belongs here, said of all, this paper
included.

(iii) From 10.3 (F2), existing macros: "Of the \exTriplesNew{} parameter sets of Section~\ref{sec:setsfound} with no
set on another group in version~2.0, our record of a set is the first public one for \exTriplesFirstOurs{}; for
\exTriplesFirstJohnson{} it is Johnson's dataset, for \exTriplesFirstGokanakonda{} Gokanakonda's preprint
(\exTriplesFirstGokanakondaList) and for \exTriplesFirstA{} the ProofXiv note~\cite{proofxiv-a}
(\exTriplesFirstAList). For \exTriplesJohnsonOther{} of them Johnson's dataset also has a set, verified here, on a
group where we have none." (new macro \exTriplesJohnsonOther = 24.)

(iv) From 10.4 (F10): "Johnson's dataset gives an answer for \openSearchExhJohnsonNone{} of the \openSearchExh{} cases
not settled here whose search of ours is exhaustive (label E or E$'$, Appendix~\ref{app:opensearch}), each time that
no set exists, as our search finds."

(v) The 1.4 overlap may be repeated here in full, so that C.4 alone holds the whole comparison: "Johnson's dataset
decides \johnsonOverlap{} of the cases settled here, \johnsonOverlapLean{} of them with Lean proofs, as his dataset
states; our record is earlier for \johnsonOverlapOursFirst{}, his for \johnsonFirst{}, and for the others
Gokanakonda's preprint or another source's."

(vi) To check before use: `papers/P2/drafts/johnson-preprints-compare.md:25-26` records that Johnson's preprints
compare themselves with our repository at commit b6867622 (pushed 19 November 2026) and credit it in many places. If
that holds for the versions cited, one sentence in C.4 saying so is the plainest evidence of the order of the work.
Not verified by this review (the preprints were not opened).

## Tone after the changes (would Gordon see who did what first, without unfairness?)

- Cases: yes. With P2 and P1 the first thing a reader meets is that this paper holds the first public record for
  13,834 of the 19,012 cases it settles (73%), and for 13,821 of the 18,997 that Johnson's dataset also decides,
  against 2,156 for Johnson and 2,966 for Gokanakonda (whose September preprint precedes us). The bulk-first claim
  is true for the case count, which is almost all nonexistence (18,555 of 19,012).
- Sets: the bulk-first claim does not hold, and the paper must not suggest it does. Johnson's dataset was first for
  394 of the 457 sets settled here and for 110 of the 141 parameter sets new to version 2.0; our record is first for
  51 sets and 28 parameter sets. The abstract (51 of the sets) and Table 16 already say so; F2's parenthesis and F5's
  "In this paper: the set" lines (if "public first" is dropped without "also in") are where a reader would suspect
  concealment. P2 names the 51 of 457 on purpose.
- What would look like hiding the overlap: the strict no-names 1.1 (the first named mention of any other source would
  then be Johnson in 1.4, and Masselot and Gokanakonda, who precede us, would not be named in the Introduction at
  all); deleting Table 8's column (two smallest "not settled here" cases have a Lean proof compiled here); the 10.3
  parenthesis as it stands; cutting Johnson's results that contain ours (keep the F9 KEEP list).
- What reads as unfair to them now: "unrefereed" (He and Wu is a preprint too); AI use stated for them in 1.1 and for
  us only at the end of 1.4; "Claimed by" over compiled Lean proofs; "were given before", which is false in our
  favour as much as against us (it also sends Johnson's certificates to a date before ours, which he does not claim).
- Balance once fixed: the paper credits Johnson's mathematics at about 25 statements and Gokanakonda, 4ndrxxs and
  ProofXiv at theirs; with the comparison in one place, those credits read as normal scholarship rather than as a
  running contest. That is the right outcome; nothing found argues against the rule.

## Decisions needed

- D1. Section 1.1: one neutral sentence naming the sources (recommended, F3) or the strict version without names.
- D2. Johnson's further results that no statement here uses or matches (F9): cut the eight listed (recommended), or
  keep some as related work.
- D3. Table 8's column: keep with the new header and the Table 5 wording (recommended), or cut it.
- D4. Problem in Section 12 on (243,121,40)-type groups: keep "Johnson's dataset claims, without public evidence,
  ..." (recommended; an open problem whose answer is claimed elsewhere should say so).
- D5. Section 5.2 opening: keep the 4ndrxxs bound as context, cut the repeated Johnson Thm. 9.1 sentence.
- D6. Table 1's Turyn row: keep Gokanakonda's qualifier (second credit, decided as F11 on 2026-12-12) or cut it.
- D7. Start date of our records: data say 6 November 2026 for 5 cases and 1 set; say "most since 7 November", or
  reconcile `zenodo/ours.py` dates with the day the repository became public.
- D8. Table 16: new order, "claimed only" column, total row, dates (typed or new macros in census.py).
- D9. Section 1.4: include "his for \johnsonFirst{}" and the sets count (recommended).
- D10. Section 10.3: claim against version 2.0 only (recommended) or keep "literature" with the new count 24.
- D11. Table 15 rows (in `data/existence/credits.tsv`): "also in" wording plus the table note.
- D12. Whether to say in C.4 that Johnson's preprints credit our repository, after checking the cited versions.

## Literature

No literature search: the question is how the paper presents sources it already cites, not whether a statement is
known. No external source was opened; dates and AI-use statements of the sources are taken from the paper's own
`refs.bib` notes and `data/cases.tsv`, not re-checked against the deposits.

## Verdict

FLAWED. The paper does not yet follow the "one home" rule, and two places are wrong rather than only misplaced:
Section 1.4 says the formal certificates of Johnson, 4ndrxxs and the ProofXiv notes "were given before", though all
three postdate our first records (F1); Section 10.3's count of 141 new parameter sets sets aside, in a parenthesis,
the source that was first for 110 of them and has Lean-verified sets on other groups for 24 (F2). The other findings
are placement and wording (F3 to F10). The counts in Table 16 and in the present 1.4 sentence were recomputed from
`data/cases.tsv` and agree with the macros; the proposed texts use only existing macros except where a new one is
named (24, 315, 13,138, the dates).

## Corrections to the text above

- D4 concerns the Section 12 problem on (243,177,96) (`sections/problems.tex:8-13`), not (243,121,40).
- Tone, fourth bullet: "were given before" is unfair to this paper, not to the other sources; drop the last item of
  that bullet ("were given before", ...).
