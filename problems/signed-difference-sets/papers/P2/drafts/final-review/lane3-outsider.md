# Lane 3: the outsider's mistakes (form and convention)

Reviewer: lane 3 of the final review (ADRIAN.md). I read the paper as a mathematician in combinatorial design theory
would, for form and convention, not for proofs. Object: `P2-review.pdf` (125 pages) in this folder. I read it front
to back through the text extraction (`pdftotext -layout`), and rendered single pages (PyMuPDF) where layout or
notation mattered (pp. 23, 118). Quotes are from the PDF. Source lines are in `papers/P2/` (paths below are relative
to that folder). My own helper script is `lane3-outsider/pg.py` (prints PDF pages from the text extraction).

Read first, as ADRIAN.md asks: `reviews/_reviews.md`, `drafts/review-decisions.md` (all blocks), and the earlier
tone and convention review `reviews/R155.md`; for two points also `reviews/R158.md` (M2) and `reviews/R148.md` (U8).
Points recorded there as fixed or decided are not reported again. Where the PDF still shows a point that an earlier
review raised and no decision settled, I say so ("known") and count it, because it is still in the copy that goes
out. Where a point was decided by the user and I still report it because this lane's order asks for it (the Use of AI
section), I say so.

Ranks as in ADRIAN.md: **wrong**, **overclaimed**, **unclear or unidiomatic**, **minor**.

Overall: the mathematics sections read like the work of someone who has read the field. The prose is plain and
mostly free of the usual machine tells (no "crucially", no "notably", no self-praise; the words "novel", "powerful",
"remarkable" never occur). What gives the outsider away is elsewhere: a private vocabulary (channel, tomography,
join, owns, fold, McFarland's descent), heading tags that a specialist would not write ("the form we use", "a
circulant weighing matrix", "a second multiplier theorem"), a labelling scheme with leaks (formalized Remarks,
a Theorem that is a special case, Results from an unrefereed preprint), the language of a lab notebook in the
running text (experiment E23, reviews R135 and R136, a git tag that will not be public), and an Introduction and
abstract that open with bookkeeping instead of mathematics. The Use of AI paragraph comes on p. 118, and nothing
before it tells the reader that the proofs and the text were produced by AI.

---

## Findings

### Wrong

**W1. The paper sends the reader to an internal tag that will not be public (pp. 72, 74, 112, 119).**
`sections/method.tex` l. 132 (11.6), `sections/ai.tex` l. 17 (Availability), `sections/appendix.tex` l. 4
(Appendix D's opening), all through the macro `\baselineTag`, set in `numbers.py` l. 17 to
`signed-difference-sets/p2-baseline-8`; also 11.1 (p. 72): "the last scan of all constants, at the tag
signed-difference-sets/p2-baseline-8".
*Problem.* The user decided on 2026-12-13 (`drafts/review-decisions.md`, send plan (3) and (4)) that the one public
tag is `signed-difference-sets/P2-v1`, on a clean snapshot without history, and that "the p2-baseline-* tags stay
internal". A reader who follows 11.6 or the Availability statement will not find `p2-baseline-8` in the public
repository.
*Why it matters.* Gordon is likely to try exactly this. A reproducibility pointer that does not resolve is the
fastest way to lose a reader's trust in a paper whose case is "check it yourself".
*Fix.* Set `BASELINE` in `numbers.py` to `signed-difference-sets/P2-v1` before the final build. In 11.1 write: "the
last scan of all constants, of the Lean sources at the tag signed-difference-sets/P2-v1, found no other axiom
among ..." (if the scan was run on identical sources at the internal tag, say "on the same Lean sources"). If the
macro is already planned to change at tagging, this finding is only a reminder.

### Overclaimed

**O1. Theorem 4.12 (no CW(195,100)) is presented as a headline result, though the paper itself shows it is an
application of known results (abstract; p. 5; p. 19).** Known: R158 M2(i) and R148 U8; not decided, still in the PDF.
`sections/abstract.tex` l. 9: "The same methods show that no circulant weighing matrix CW(195, 100) exists."
`sections/introduction.tex` (1.3, first bullet): "A circulant weighing matrix (Theorem 4.12)". `sections/characters.tex`
l. 256: "Theorem 4.12 (a circulant weighing matrix)". On p. 19 the paper says: "The theorem also follows from the
nonexistence of a CW(65, 25), by [5, Thm. 4(i)]".
*Problem (my angle, beyond R158).* Every other single parameter set excluded in Sections 3 to 8 is an Example
(Examples 3.3, 3.5, 4.17, 4.23, 4.25, 5.8, 5.11, 6.5, 6.8, 7.17, 8.3). This one, with a two-line proof from
Proposition 4.11, is a Theorem, stands first among the "five" new results, and is in the abstract. A specialist reads
the label as a claim of weight that the text then withdraws.
*Fix.* In the abstract: "It also settles CW(195, 100), a circulant weighing matrix listed as open by Arasu, Gordon
and Zhang." Move the bullet to the end of 1.3 and begin it: "An application. There is no CW(195, 100) ... The proof
is Turyn's argument on the quotient Z_65; the case also follows from Arasu's reduction theorem and the nonexistence
of a CW(65, 25)." Keep the label "Theorem 4.12" if the Lean index needs it, but drop the tag "(a circulant weighing
matrix)", which names a kind of object, not a result.

**O2. The label E ("exhaustive") rests in part on reviews by AI agents (p. 100; pp. 67 to 69).**
`sections/searches.tex` l. 124: "We call a search that finds no set exhaustive only if it is complete, runs in exact
arithmetic ..., and every reduction it uses is a formalized theorem, a published result or was examined in a review
by an AI agent, recorded with the data." And: "For 114 of the 532 cases labelled E a reduction rests on such a review
only".
*Problem.* "Exhaustive" is a strong word in this field; it means a complete search whose reductions are proved. A
reduction "examined in a review by an AI agent" is neither proved by a person nor formalized. The text is honest about
it, but the label then says more than the evidence, and Section 10.4 (p. 67) repeats "For 532 of these the search is
exhaustive" without the caveat.
*Why it matters.* This is the one sentence in the paper that asks the reader to accept an AI review as a standard of
proof. An editor or Gordon who reads it will discount every E label, including the 418 that do not need it.
*Fix.* Split the label: "E: complete, exact search whose reductions are formalized or published (418 cases); E':
the same, but a reduction is proved only in our notes (114 cases)." Or move the 114 to N. In 10.4: "For 532 of these
a complete search finds none (label E; for 114 of them a reduction is not published or formalized, Appendix B.3)."

**O3. Table 1's "New" block puts small observations next to the real results (p. 4).**
`sections/introduction.tex` l. 71 to 80 (block "New"): "Bounds on the number of coefficients −1, from G−D ⩾ 0 (in
part in [56])", "Orbit counting with forced cosets and forced zeros", "a skew Hadamard difference set minus a partial
difference set".
*Problem.* Proposition 9.10 has, by the paper's own remark on p. 62 (from Arasu, Jungnickel, Ma and Pott), a single
instance besides the trivial ones, (243, 121, 40). The complement bounds are a two-line count. Listed under "New" in
the paper's map of the theory, next to the slice congruences and the Sylow divisibility, they make the block look
padded, and a specialist will smile at the skew-Hadamard line.
*Fix.* Keep the block to the results of 1.3 and the slice congruences, line sums and the signed Arasu-Ma theorem.
Change the last row to "Signed combinations of relative difference sets (§9.2)" and drop "a skew Hadamard difference
set minus a partial difference set" from Table 1 (Proposition 9.10 keeps its place in 9.4).

**O4. The title says the whole paper is "formally verified in Lean" (p. 1).**
`main.tex` l. 68 to 72: "Signed difference sets in abelian groups: classical methods, new nonexistence criteria and
constructions, formally verified in Lean".
*Problem.* Six numbered statements carry a dagger, the words "not formalized" occur 39 times in the body, and Sections 9.5,
10.5, 10.6 and Appendix B rest on computations. The title's last clause attaches to all three items of its list. It
is also a list of three with a coda, the shape a reader learns to associate with generated text.
*Fix.* "Signed difference sets in abelian groups: nonexistence criteria and constructions, with a Lean-checked
application to Gordon's table" (or one of the candidates on record in decision Cv1, which avoid the overclaim).

### Unclear or unidiomatic

**U1. Nothing before p. 118 tells the reader that the mathematics, the proofs and the text were produced by AI
(abstract; Section 1; p. 118).**
`sections/ai.tex` l. 4 to 10 is placed after Appendix D (`main.tex` l. 108). The abstract and Introduction are
silent on it.
*Problem.* For an ordinary paper an AI statement before the references is the convention (R155 M3 moved it there,
rightly). For this paper the AI statement is not a side note: it says the AI "found and proved the new nonexistence
criteria and constructions ... and wrote ... this text". A reader who meets that on p. 118, after 117 pages read as a
mathematician's work, will feel misled, even though nothing was hidden.
*Why it matters.* Gordon and any editor will form their view of the paper in the first five pages.
*Fix.* One sentence at the end of 1.4: "The mathematics, the Lean proofs, the programs and this text were produced
with AI tools under the author's direction; the statement on the use of AI before the references says what was
checked and how." Optionally a footnote to the author line on p. 1 with the same content.

**U2. The Use of AI paragraph does not say what a human checked (p. 118).** The wording is the user's (decisions of
2026-12-05 and 2026-12-06 (5)); I report it because this lane's order asks what an editor would miss. Known in part:
R155 W1 (ii).
`sections/ai.tex` l. 5 to 10: "They searched the literature, found and proved the new nonexistence criteria and
constructions, ran the computer searches, and wrote the Lean proofs, the programs and this text. ... separate AI agents
tried to refute every result and checked its credits before I approved it. ... I am responsible for the content of
this paper."
*Problem.* An editor's first question is: who vouches for what Lean does not check? The paragraph says what the AI did
and that the author "approved", but not on what basis, and not that the proofs of the daggered statements and the
"(not formalized)" sentences were checked by no person. The earlier "About this work" version said "not a
mathematician"; the final one does not. Johnson's preprints are cited with "not checked by a person, as the preprint
states" ([54], [55], [57], [58]); a reader will ask the same of this paper and not find the answer.
*Fix (additive, keeps the user's wording).* Add before the last sentence: "I checked that each Lean statement of
Section 11.1 and each case key says what the paper says; no person has checked the paper proofs of the statements
with a dagger or of the sentences marked (not formalized)." Adjust to what is true.

**U3. The Introduction opens with bookkeeping and private terms, and "settle" is used for cases others answered
first (p. 3; abstract).**
`sections/introduction.tex` l. 3 to 11: "Of the cases in the table of signed difference sets that Gordon maintains
[37] (a case is a parameter set with one group; Section 1.1), 22,325 are open in its version 2.0 [38]. We settle
19,012 of them (85.2%) ... We settle a case when our own answer ... is a theorem that ... Lean 4 ... has checked ...; we
credit a settled case to whoever stated its answer in public first (Table 16). We verify a case when ..."
*Problem.* (a) The first paragraph defines three working terms and a credit rule before the reader has been told what
a signed difference set is. Papers in this field open with the object, its history and the question. (b) In the
field "we settle a case" means "we are the ones who decide it". Here it means "our own answer is a Lean theorem",
and by the abstract's next sentence 5,178 of the 19,012 cases (19,012 minus 13,834), and 406 of the 457 sets, were
answered in public by others first. The definition is stated, but a reader who skims the abstract takes the ordinary
meaning. The terms themselves were decided (2026-12-06 (1)); the order and the abstract's wording were not.
*Fix.* Put 1.1's first paragraph (the definition of a signed difference set and its history) first, and the
paragraph on counts and terms after it. In the abstract: "Of the 22,325 cases that version 2.0 of Gordon's table ...
lists as open, we decide 19,012 by our own Lean-checked answers: a set in 457 cases and a proof of nonexistence in
18,555. For 13,834 of these cases and 51 of the sets no earlier public answer is known to us." Keep "settled here" as
the technical term in the body.

**U4. "Version 2.0" is the paper's own name for a commit of Gordon's repository, but the abstract presents it as
Gordon's version (pp. 1, 64).**
`sections/census.tex` l. 19: "We call the state of the table on 12 November 2026 [38] version 2.0." The bibliography
gives [37] as "Version 1.2 (24 April 2026)" but [38] only as "File sds.json at commit 0363d5b (12 November 2026,
'Final update to SDS dataset, code.')". The abstract says "version 2.0 of Gordon's table".
*Problem.* Gordon is the reader. If he did not call it version 2.0, the abstract names his table's version for him;
if he did, "We call" is wrong and [38] should carry the label.
*Fix.* If the repository or Gordon labels it 2.0: in [38] write "Version 2.0, file sds.json at commit 0363d5b (12
November 2026)", and in 10.1 "Version 2.0 of the table (12 November 2026) adds ...". If not: in the abstract "the
state of Gordon's table of 12 November 2026 (here called version 2.0)".

**U5. The Introduction names its sources without saying what they are, and omits He and Wu (p. 3).**
`sections/introduction.tex` l. 29 to 33: "the public sources that decide cases of the table are the datasets of
Masselot [71] and Johnson [56], the preprints of Gokanakonda [33] and Johnson [54, 55, 57, 58], two ProofXiv notes [79,
80] and the repository of 4ndrxxs [1]."
*Problem.* A specialist who has not followed the autumn of 2026 meets a GitHub handle and "ProofXiv notes" with no
explanation; only the bibliography and C.4 (p. 111) say that most of these sources were generated with AI tools and
are unrefereed, and that all of them appeared between August and December 2026. Meanwhile He and Wu [47], who decided 45,364 cases
of version 1.2, the largest single contribution before this paper, are not mentioned in the Introduction at all (only
in 10.1 and in credit lines). An editor expects the main prior work in the Introduction.
*Fix.* Replace the sentence by: "He and Wu [47] decided most of the open cases of version 1.2 of the table; version
2.0 includes their results. Since August 2026 several unrefereed public sources, most of them produced with AI
tools, have decided further cases: the datasets of Masselot [71] and Johnson [56], the preprints of Gokanakonda [33]
and Johnson [54, 55, 57, 58], two notes on the ProofXiv platform [79, 80] and a GitHub repository [1]."

**U6. Priority clauses "first public in his dataset" remain in seven credit lines (pp. 13, 17, 23, 38, 45, 92).**
`sections/counting.tex` l. 104 ("It is also in Johnson's dataset [56], where it was first public."),
`sections/characters.tex` l. 188 and l. 468 (p. 23: "that case is first public in his dataset [56]"), `sections/multipliers.tex` l. 99 and l. 457, `sections/technical.tex` l. 889 and l. 914.
*Problem.* The decision of 2026-12-02 on credit lines says: "No dates, no 'first', no 'independently': that narrative
is for the Introduction's related-work paragraph and the sources table." The decision of 2026-12-06 (9) replaced
"found independently" by "also in [x]"; the "first public" clauses stayed. Repeated at statement after statement, they
read as priority bookkeeping, which R155 U3 described.
*Fix.* At each place: "It is also in Johnson's dataset [56]." or "This is Johnson's [55, Lemma 4.1] for c < p^r; see
also [56]." Priority stays in Table 16 and C.4.

**U7. A private vocabulary where the field has words (pp. 4, 9, 16, 48, 50, 53, 55, 66, 102).** "Channel",
"line tomography", "join" and "owns" are known (R155 U4, not decided); the others are new here.
- "We call a twisted contraction a channel for short, the name used below" (`sections/lines.tex` l. 277; 31
  occurrences of "channel"). Arasu and Ma and Tan speak of "the image of D in Z[ζ_d][H]". Fix: keep "twisted
  contraction" throughout; Theorem 8.9 "(the twisted contraction of order p on a cyclic group)".
- "We call this test line tomography" (`sections/lines.tex` l. 49; also "tomography modulo 4", Prop. A.35). Fix: "the
  line-sum test"; Prop. A.35 "(line sums modulo 4)".
- "we say that y_L owns the line L" (`sections/lines.tex` l. 140; `technical.tex` l. 263 to 314). Fix: "y_L is the
  carrier of L" or simply "L lies over y_L".
- "We call D_0 − D_1 the fold of D; in [10, 9] folding means the contraction." (`sections/preliminaries.tex` l. 161).
  The paper notes the clash itself. Fix: avoid the clashing word: "the twisted image of D" or "the image of D under
  [u] ↦ −1"; Lemma 2.6 "(the image under a character of order 2)".
- "McFarland's descent" (Table 1, `sections/introduction.tex` l. 50; Table 13) and "Corollary 4.7 (descent)"
  (`sections/characters.tex` l. 125). McFarland's paper [73] is "Sub-difference sets of Hadamard difference sets", and
  "descent" in this paper also means Schmidt's field descent (Section 6). Fix: "McFarland's sub-difference set theorem"
  in Table 1 and Table 13; Corollary 4.7 "(sub-difference sets)".
- "The zero-count bound for weighing matrices of odd order" (Table 1, `introduction.tex` l. 57) names the result that
  Section 3.1 calls "support parity" (Theorem 3.1). One name for one result.
- Table 4's method names (p. 66): "Spectral annealing", "Norm-equation lists with a spectral decision", "Iterated
  projections, or an integer program, on the spectrum", "Inertia descent", "Fibre transfer to another complement".
  The table stays by decision (2026-12-06 (6), L2); the names are engineering jargon that a design theorist will not
  parse. Fix: "Simulated annealing on |χ(D)|^2", "Solutions of αᾱ = n for the character values", "Alternating
  projections", "Search guided by Theorem 6.7", and define them in one line each in B.2, which already does so.

**U8. Heading tags a specialist would not write (pp. 19, 33, 35, 45, 53).**
`sections/fielddescent.tex` l. 71 and `sections/lines.tex` l. 310: "Corollary 6.3 (the form we use)", "Corollary 8.8
(the form we use)"; `sections/fielddescent.tex` l. 140: "Theorem 6.7 (the inertia theorem)"; `sections/multipliers.tex`
l. 425: "Theorem 7.12 (a second multiplier theorem; a special case of Theorem 7.11)"; `sections/characters.tex`
l. 256: "Theorem 4.12 (a circulant weighing matrix)".
*Problem.* A tag names the content of a result. "The form we use" names a role. "The inertia theorem" sounds like a
named classical theorem, which it is not. "A second multiplier theorem" collides with "the Second Multiplier
Theorem", which Proposition 7.5 says fails for signed difference sets; a reader of 7.4 will think the paper contradicts
itself.
*Fix.* Corollary 6.3 "(field descent along a chain)"; Corollary 8.8 "(Tan's theorem on a cyclic quotient)"; Theorem
6.7 "(no f with f f^(−1) = p + µZ_{pe})"; Theorem 7.12 "(a multiplier theorem with a size condition)" and see U9;
Theorem 4.12 without tag (O1).

**U9. Statements labelled against the paper's own rules (pp. 6, 8, 28, 45, 79, 113 to 117).**
The rule (`sections/preliminaries.tex` l. 6 to 12, p. 6): "Every numbered Theorem, Proposition, Lemma and Corollary
without a dagger is formalized. A Result is a known theorem, quoted with its source ... A theorem from an unrefereed
source that we formalize, such as Johnson's Theorem 7.11, is a Theorem with its author in the heading."
- Remarks 5.4, 7.13 and A.9 are formalized and settle cases (Appendix D rows "Rem. 5.4 WilbrinkQuot.IsSDS.w2q ...",
  "Rem. 7.13 General.pow_mul_pow_dvd_cross_ram", "Rem. A.9 MaTowerCert.not_hasSDS (as a test)"), but the rule does not
  cover Remarks, so the reader cannot tell. Remark 7.13 is a full statement with hypotheses and a conclusion
  (`sections/multipliers.tex` l. 446). Fix: make them Propositions (5.4, 7.13) or a Corollary (A.9).
- Theorem 7.12 is announced as "a special case of Theorem 7.11" (heading, and twice more on pp. 44 and 45). A special
  case of the preceding theorem is a Corollary. Fix: "Corollary 7.12".
- Results 2.3, 2.5 and 2.7 are taken from He and Wu [47], an arXiv preprint of 2026, that is, an unrefereed source,
  which by the rule should give a Theorem with the author's name. Either the rule or the labels must change. Fix:
  "A Result is a theorem of another source, published or not, quoted with its source; Johnson's Theorem 7.11 is
  printed as a Theorem because we state and formalize it in a form of our own." (If that is the reason.)
- Trivial facts as numbered Results: "Result 2.3 (see the proof of [47, Thm. 4.4]). If D is a signed difference set,
  then so are [g]D for every g ∈ G and −D." (`preliminaries.tex` l. 75); Result 2.2 restates (2.2) of the next page;
  "Result 4.4 (Kronecker; see [85, Result 2.3])" (`characters.tex` l. 87). An insider writes "Clearly every translate
  [g]D and −D is again a signed difference set with the same parameters" and "by Kronecker's theorem". Citing the
  proof of a 2026 preprint for the first is what a specialist would smile at. If the Lean index needs a row, the
  row can point to the sentence.
- Similarly, Lemma 4.3's one-line inequality is attributed to "the variance bound of Bhatia and Davis [21]" (p. 15,
  `characters.tex` l. 79). Harmless, but a specialist would just write "summing over h".

**U10. Hypotheses stated through quotients where the field states them through v or the rank (pp. 1, 5, 25, 26).**
`sections/introduction.tex` l. 122: "Let G have a quotient of order p^t for an odd prime p." `sections/characters.tex`
l. 599 and l. 127 of the Introduction: "If G has a quotient isomorphic to Z_3^r, then r ⩽ 2w + 1". Abstract: "a rank
bound for elementary abelian 3-quotients".
*Problem.* For a finite abelian group these hypotheses are "p^t divides v" and "the Sylow 3-subgroup of G has rank at
least r". Phrasing them through quotients makes the reader stop to check whether something more is meant. The name
"Sylow divisibility" fits only once the hypothesis is written with p^t | v.
*Fix.* Introduction: "Let p be an odd prime with p^t | v. If p^e | n, then p^min(t, ⌈e/2⌉) divides s." Cube rule: "then
the Sylow 3-subgroup of G has rank at most 2w + 1." Abstract: "a bound on the 3-rank of the group". The theorems in
Section 4 may keep H, with one sentence that every p^t | v gives such a quotient.

**U11. "Credit" in two senses (pp. 3, 64, 101).**
`sections/introduction.tex` l. 9: "we credit a settled case to whoever stated its answer in public first";
`sections/census.tex` l. 29: "We credit each case that we settle to the first family of results, in the order of the
sections, that settles it"; Table 12 column "Credited" (`sections/tables.tex` l. 7 to 16).
*Problem.* The first is credit to a person, the second is an assignment of a case to a section for a statistic. A
reader of Table 12 will think "Credited 10,749" for Section 4 is a statement about authorship.
*Fix.* In 10.2: "We assign each case that we settle to the first family of results, in the order of the sections,
that settles it". In Table 12 and Figure 4's caption: "Assigned" instead of "Credited". (Decision 8 of 2026-12-03 had
already taken "Credited" out of the criteria table.)

**U12. Symbols used before or without explanation (pp. 23, 37, 38, 44).**
- `sections/characters.tex` l. 490 (p. 23): "If the X_U may have any integer coefficients, its conclusion holds on
  Z_3^2". X_U is never introduced in Section 4; the form of the Ma-Schmidt lemma with X_U appears only in Problem 3 on
  p. 75. Fix: state the lemma's form once in Example 4.20: "it writes D = Σ_U U X_U + K Y with subsets X_U, Y (Problem
  3)".
- `sections/multipliers.tex` l. 23 (p. 37): "Here M(m, b) is the function defined in [42, §2.3]". The reader is given
  no idea what it is, and M(n, e) already denotes the set of (2.5). l. 106: "McFarland's function M′ [63, §5]", also
  unexplained. l. 394: M_t, a third object. Fix: rename Gordon and Schmidt's function (for example μ(m, b)) and give it
  in one line, or say in words what the second alternative asks.

**U13. Letters that change meaning (pp. 5, 14, 35, 48, 59).** Known in part: R155 M1 (s, c, µ) and R139 U2 (n = |N|).
New here:
- The order of N is m in the Introduction's statement of Theorem 9.6 (`introduction.tex` l. 135: "a subgroup N of
  order m ⩾ 2") but n in Section 9.2 (`constructions.tex` l. 157: "In the rest of this subsection n denotes the order
  of N"), where n is also k − λ of the signed difference set. Fix: use m in Section 9.2 as in the Introduction.
- e is an exponent (e = exp H, p. 27; p^e | n, Theorem 4.22) and a prime in Theorem 6.7 ("Let p ≠ e be odd primes",
  `fielddescent.tex` l. 141). Fix: "Let p ≠ r be odd primes ... Z_{pr}".
- N is |H| in Section 4, a subgroup in Section 9, and a number of homomorphisms in Lemma 8.1. Fix: |H| written out in
  Lemma 8.1's count, or ℓ there.
- q is a prime throughout and |R| in Section 9.2. Fix: keep q for |R| only if Q (the prime power of Bose's
  construction) is renamed; better k_R = |R|.

### Minor

**M1. "A case is a theorem" (pp. 1, 118).** Abstract (`abstract.tex` l. 9 to 10): "Every case we settle or verify is a
theorem checked by the Lean 4 proof assistant." Use of AI: "Every case settled here is a Lean 4 theorem". A case is a
parameter set with a group. Fix: "For every case we settle or verify, the answer is a theorem checked by the Lean 4
proof assistant."

**M2. Sentences that sound generated or are hard to parse.** Each with an insider's wording.
- p. 3 (`introduction.tex` l. 40): "One principle decides most of these questions. It is a guide to the proofs and not
  a theorem; each result it leads to is proved in its place." Fix: "Most of the transfer rests on one observation."
- p. 6 (`preliminaries.tex` l. 4): "First, the conventions on what is checked in Lean (Section 11)." (a fragment). Fix:
  "We begin with the conventions on what is checked in Lean."
- p. 6 (`introduction.tex` l. 142): "The 457 sets have 146 parameter sets; the sets come from searches and
  constructions (Section 9, Appendix B)." Fix: "The 457 sets have 146 distinct parameters; they were found by computer
  searches and by the constructions of Section 9 (Appendix B)."
- p. 15 (`characters.tex` l. 79): "It is a test without a search". Fix: "It excludes a case without a search".
- p. 17 (`characters.tex` l. 154): "their moments leave a single shape." Fix: "the first two moments force the
  contraction to have a single non-constant coefficient."
- p. 34 (`fielddescent.tex` l. 91): "Condition (b) follows from (a); it is listed because the proof uses it." Fix: drop
  (b) from the statement and say "by (a), every prime divisor of u divides d_{i+1}" in the proof, or "(b) is implied
  by (a); we state it for later reference."
- p. 64 (`census.tex` l. 24): "The 22,325 cases that version 2.0 lists as open, open in version 2.0, are the reference
  for every count of this paper." Fix: "We call the 22,325 cases that version 2.0 lists as open the cases open in
  version 2.0; every count of this paper refers to them."
- p. 68 (`census.tex` l. 152 to 153): "but 556 are not settled here, the type with the most cases not settled here."
  The phrase "not settled here" occurs 35 times in the body, 23 times as "the cases not settled here". Fix: define
  "the remaining cases" once in 10.5 and use it.

**M3. The lab notebook in the running text (pp. 70, 71, 75).** `census.tex` l. 234: "experiments E20 and E21 of our
repository"; l. 269: "census.py in papers/P2 and experiment E23"; l. 279: "experiment E36"; `problems.tex` l. 24:
"(reviews R135 and R136 in our repository)"; `census.tex` l. 223: Lean names "General.IsRDS.isSquare_card_of_cyclic
and General.not_isRDS_469" in 10.6. The density decision of 2026-12-01 says "no Lean names or counts in the running
text". Fix: one sentence in 11.6 that maps "the computations of Sections 10.5, 10.6 and Problem 2" to folders; in the
text "(computed, not formalized; Section 11.6)". Lean names to Appendix D.

**M4. "A set" for a signed difference set (p. 64).** `census.tex` l. 12: "From here on, a set means a signed difference
set." In the same sections "set" also means a subset (difference sets, partial difference sets, "the minus points form
a partial difference set"). Fix: keep "signed difference set" or define the abbreviation "SDS", as Gordon's table does.

**M5. Example 10.1 is not one of "the signed difference sets of this paper" (p. 65).** `census.tex` l. 48: "The
smallest set that our searches found, with parameters (25, 12, 1) in Z5 × Z5 (a case that Masselot's dataset [71]
decided first and version 2.0 also decides)". A case decided in version 2.0 is not among the 457, yet it opens 10.3.
Fix: "The smallest set our searches found (in a case that version 2.0 already decides, so not among the 457) is ...",
or take the smallest of the 457.

**M6. The Introduction's F-bound bullet points to an equation (p. 5).** `introduction.tex` l. 132: "lies in the set M(n,
u) of (2.5)". Fix: "lies in M(n, u), the set of t ≡ p^f (mod u) for every prime p | n (McFarland's multipliers)".

**M7. "(Johnson's dataset not counted)" (p. 65).** `census.tex` l. 42. A specialist will ask why. Known as R158 m4.
Fix: "no set with these parameters on another group is in version 2.0 or in the literature; Johnson's dataset has
sets with ... of them on other groups."

**M8. Bibliography form (pp. 119 to 125).** Journal names are abbreviated in some entries and not in others ("Canad.
J. Math." [61] and "Canadian Journal of Mathematics" [45], [53]; "J. Algebraic Combin." [41] and "Journal of
Algebraic Combinatorics" [16], [32], [48]); [76] has no volume or pages. Fix: one style (EJC uses full names or the
AMS abbreviations, but one of them); lane 2 checks the data.

**M9. The group is written additively with a basis [x] (p. 7).** Pott, Beth-Jungnickel-Lenz, Ma, Schmidt and Arasu write
G multiplicatively, so that G ⊂ Z[G] and D^(t) = Σ d_g g^t. The additive choice is defensible (it matches Lean and the
invariant factors of the table) but a reader trips on "[g]D" for a translate and on "⟨(0, 1)⟩[(2, 0)]" in Example
4.20. Fix: one clause in 2.1: "We write G additively, as Lean does, and so write [x] for the element x of G in Z[G];
in the multiplicative notation of [78] [x]D is xD."

---

## Findings by rank

| Rank | Count | Findings |
|---|---|---|
| Wrong | 1 | W1 |
| Overclaimed | 4 | O1 (known, R158 M2), O2, O3, O4 |
| Unclear or unidiomatic | 13 | U1, U2 (decided wording; reported on the lane's order), U3, U4, U5, U6, U7 (partly known, R155 U4), U8, U9, U10, U11, U12, U13 (partly known) |
| Minor | 9 | M1 to M9 |

## Checked and found correct

- **Prose tone.** No empty emphasis, no self-praise, no "novel", "powerful", "remarkable", "crucially", "first time" in
  the body; hedges are rare ("as far as we know" three times, each about priority; "we do not know" twice, both
  genuine open questions). Credit is given at each statement in one clause, as in the field.
- **The Result convention** is used as in Pott's book and Schmidt's notes for the classical theorems (Turyn, Ma,
  McFarland, Schmidt, Tan, Gordon-Schmidt), with the source in the heading, and "Corollary (the form we use)" after a
  Result where the published form differs (decision En3). The exceptions are listed in U9.
- **Standard terms used correctly:** contraction, coset sums (intersection numbers), self-conjugate prime (Turyn's
  definition), decomposition group, multiplier, numerical multiplier and "multiplier up to sign" (decision Cv28 is
  applied), relative difference set with forbidden subgroup, semiregular, partial difference set (Ma's survey
  parameters), skew Hadamard difference set, Paley type, negative Latin square type, covering extended building sets
  (Davis-Jedwab), F(u, n) (Schmidt), group invariant and circulant weighing matrices, CW(v, k).
- **The dagger and "(not formalized)" convention** is now stated in Section 2 before the first Result (R155 U2 fixed).
- **Figure and table captions** say what is shown (decision Cv18), on the pages I checked (Tables 1 to 12, Figures 1 to
  4).
- **End matter placement** after the appendices and before the references (R155 M3 fixed); one availability text in
  11.6 with a short pointer from the end matter.
- **"Found independently"** no longer occurs (decision 2026-12-06 (9) applied); what remains is U6.
- **The Use of AI paragraph** contains the four changes of 2026-12-06 (5): models named, "the new nonexistence
  criteria", "separate AI agents", "I am responsible for the content of this paper."
- **Section 1.4** now names the earlier formal certificates (Masselot's DRAT proofs, 4ndrxxs, Johnson, ProofXiv),
  as R155 O1 asked.
- **The Introduction's five highlights** state hypotheses and conclusions in full, without forward references to
  definitions, except M6.

## Not covered

- Proofs, numbers, cross-references and citations (lanes 1, 2, 4 and 5). Where a form point touches a credit (U9's He
  and Wu labels, M8's bibliography), I report only the form.
- Appendix A (pp. 76 to 97) was read for headings, labels and vocabulary only, not sentence by sentence; Appendix C's
  tables (pp. 101 to 112) and Appendix D (pp. 112 to 118) were skimmed for terms and labels, not row by row.
- Layout beyond pp. 23 and 118 (rendered); the text extraction does not show floats and page breaks reliably, so I
  report no layout findings (decision L-a to L-g covers layout).
- Third-party papers: none opened for this lane; the conventions I compare with (Pott 1995, Beth-Jungnickel-Lenz,
  Schmidt 2002, the papers of Arasu, Ma, Schmidt and Gordon) are from my knowledge of the field, not checked against
  copies here. "Not checked": whether Gordon's repository itself labels the 12 November 2026 state "version 2.0"
  (U4).
