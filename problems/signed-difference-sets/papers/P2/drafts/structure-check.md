# P2 structure check against five papers of the field (2026-12-05)

A judgement, not edits. P2 = `build/main.pdf` of 2026-12-05 03:01 (124 pp, EJC layout, A4 12pt, about 63,700 words,
about 510 words per page). Comparison papers, read for structure only (`scratch/lit-p2/`, pdftotext):

| Paper | File | Pages | Words | Layout |
|---|---|---|---|---|
| Davis, Jedwab, "A unifying construction for difference sets", JCTA 1997 (DJ) | davis-jedwab-1997.pdf | 66 | 34,800 | JCTA pages, ~530 words/p |
| Leung, Schmidt, "The field descent method" (LS) | leung-schmidt.pdf | 22 | 7,200 | A4 preprint, ~360 words/p |
| Arasu, Gordon, Zhang 2021 (AGZ) | agz.pdf | 12 | 6,400 | letter preprint, ~540 words/p |
| Tan, "Character and multiplier obstructions for CW", arXiv 2608.18468 v2 (Tan) | tan26.pdf | 20 | 7,400 | letter preprint, ~370 words/p |
| He, Chen, Ge 2024 (HCG) | hcg.pdf | 18 | 8,300 | letter preprint, ~470 words/p |

Two caveats on the set. `leung-schmidt.pdf` is the DCC 2005 field-descent preprint (22 pp), not the 45-page JCTA
anti-field-descent paper; the only long theory paper of the five is DJ. Tan is an unrefereed 2026 preprint whose
Section 9 says GPT-5.6 Pro was used "to explore proof approaches ... and improve the exposition" (author-checked);
its structure is weighed below the four refereed papers.

Method. Page spans and words per section from the PDF text; numbered statements counted from their headings (P2 also
from the `.tex`, which is exact). Openings = text between a section heading and its first statement or subsection.
For each statement, what precedes it was classified: a lead-in sentence, or nothing (straight after a heading or a
proof). Prose shares for P2 come from the `.tex` (math counted as one token, which flatters prose); for the five they
can only be estimated (proof ends are not marked in most PDFs), so the comparison rests on statement density and
lead-ins, which are measured the same way for all six.

## Verdicts in brief

1. **Navigation and connecting text.** The body has enough: openings longer than four of the five papers', lead-ins
   before 64 to 100 % of statements (the field: half to three quarters). Missing: a map for Section 4.2 (7 pp, five
   run-in paragraphs, a 23-word lead-in), forward pointers in Section 4's opening, and Appendix A's lead-ins
   (42 % of its statements follow a proof or heading directly).
2. **Density.** P2 sits at the field's norm: 3.1 numbered statements per 1,000 words (body) and 3.2 (Appendix A)
   against 3.2 to 3.9 for LS, AGZ, Tan, HCG and 2.0 for DJ. Auxiliary lemmas sit next to their use, as in all five.
3. **Appendices.** 37 % of P2's pages against 0 to 6 % in the five; normal in share only for table appendices
   (Nelson-Swartz, about a third). Appendix A is principled, not a dump: 39 of its 43 items follow one rule
   (restriction of a body criterion to a group shape, an equality case or single parameter sets, or a finite
   certificate as hypothesis); four misfits in A and one in the body (Proposition 8.5, Z7 x Z49). Keep A, state the
   rule, move the five misfits; do not fold A back; keep Section 4's three blocks in Section 4.
4. **Trim.** The large, rule-consistent gains are outside the theory: Appendix D (-7 pp) and C.3/C.4 (-4.5 pp) to the
   data release. With the misfit moves and the added lead-ins: about 111 pp; with C.2 also out, 108; the rest to ~100
   by wording, mainly Sections 8, 10 and 11.

## 1. Section openings and lead-ins

### What the five do

- **Every section opens with a statement of purpose, usually 2 to 4 sentences, "In this section we ...".**
  LS: Section 3, 71 words ("In this section, we show that group ring elements whose character values have a prescribed
  absolute value can be decomposed ... The applications of this method will be given in the remaining sections. The
  following theorem together with Theorem B are the central results of this paper."); Section 4, 38 words. AGZ
  Section 3, 53 words ("All these proofs may be done by hand ... In later sections, we will look at more difficult
  parameters"); Section 4, 62 words, a motivation ("For most of the remaining open cases ... we do not have any
  multipliers ... The following theorem, due to McFarland, will sometimes allow us to obtain multipliers in these
  cases"). Tan Sections 4 to 6: 59 to 80 words, each previewing the method per case ("For order 105 we apply a
  nonprincipal character of the C3 kernel ... For order 140 we apply the real-valued character"). HCG: 39 to 81 words,
  258 and 342 where the opening also sets up notation.
- **The one long paper writes longer openings, and they point forward.** DJ openings: 106 to 826 words, median about
  400 (two thirds of a page). They say what the section uses and where its results go: Section 4, "This will be used
  to provide the families of BSs needed for both the construction of difference sets in Sections 5 and 6 and for the
  construction of semi-regular RDSs in Section 8"; Section 7 (13 pp, no subsections) opens with 428 words on its plan.
- **Roadmaps.** HCG has "The rest of this paper is organized as follows"; LS a sentence in the introduction; DJ puts
  its roadmap at the end of Section 2, after the definitions it needs ("The remainder of the paper is concerned with
  ... In Section 3 we give ..."). AGZ bridges sections with one sentence ("In the next section we will use this
  framework to demonstrate that various CW(n, k) do not exist"). Tan has a whole navigation section, Section 3 "Proof
  architecture and relation to previous methods" (3 of 17 body pages), with one schematic chain per case
  ("CW(105,36) -> ICW3(35,36) -> Z[w][C35] -> F3[C35] -> no Eisenstein-unit lift").
- **Statement lead-ins are one sentence, 5 to 25 words**, and about half to three quarters of statements have one:
  LS about 11 of 25 ("The following is a standard result [6, Chapter VI, Lemma 3.5].", "The following result extends
  this bound considerably."), AGZ about 14 of 18 ("This rules out many such parameters, one of which is in Strassler's
  table and was open:", "Finally, we have:"), Tan about 12 of 19 ("The C3-character reduction from Theorem 3.1
  supplies the additional obstruction."), HCG about 15 of 23 ("By Lemmas 3.3-3.5 and Theorem 3.7, we can easily get
  the following corollaries."). The rest follow a proof or a subsection heading directly. After a proof the field
  often adds one sentence of significance (LS: "Theorem 4.1 is the key to the proof of [17, Corollary 3.3], which is
  crucial in the proof of Lander's conjecture").
- **Subsections start with their statement when the section opening announced it** (Tan 6.1 to 6.3 start with
  Theorem 6.1, 6.3, 6.4; LS and DJ have long sections without subsections, carried by the opening).

### P2 measured

Openings in `.tex` words (math as one token; about 1.5 times that in PDF words), statements with a lead-in of at least
12 words, and the longest subsection.

| Section | Pages | Opening | Stmts | With lead-in | After heading | After proof | Note |
|---|---|---|---|---|---|---|---|
| 1 Introduction | 3-6 | 103 | 1 | - | - | - | 1.5 Organization: one paragraph roadmap |
| 2 Preliminaries | 6-10 | 22 | 12 | 7 | 2 | 3 | 2.2 and 2.4 start with a statement |
| 3 Counting | 11-13 | 107 | 7 | 4 | 3 | 0 | 3.1-3.3 start with their theorem |
| 4 Self-conjugacy | 14-26 | 151 | 25 | 19 | 2 | 4 | 4.2: 7 pp, 12 stmts, five run-in paragraphs, lead-in 23 words |
| 5 Prime once | 27-31 | 139 | 11 | 7 | 0 | 4 | 5.2 lead-in 162 words |
| 6 Field descent | 32-35 | 84 | 8 | 8 | 0 | 0 | |
| 7 Multipliers | 36-47 | 93 | 17 | 14 | 0 | 3 | subsection lead-ins 35-161 |
| 8 Several quotients | 47-55 | 189 | 9 | 9 | 0 | 0 | Z7 x Z49 paragraph, 2 pp |
| 9 Constructions | 56-63 | 108 | 12 | 10 | 1 | 1 | |
| 10 Gordon's table | 64-70 | 78 | 1 | - | - | - | prose; "How to attack a case" |
| 11 Lean | 70-74 | 34 | 0 | - | - | - | prose |
| App. A | 76-96 | 70 | 43 | 25 | 3 | 15 | median prose before a statement 6 words |

Prose before a statement (after the previous statement or proof), median in `.tex` words: Sections 3 to 9: 96, 50, 30,
72, 75, 68, 125; Appendix A: 6, with 15 of 24 gaps under 15 words.

### Verdict

P2's body is not short of connecting text. Its section openings (84 to 189 `.tex` words, so about 130 to 280 PDF words)
are longer than the 2-to-4-sentence openings of LS, AGZ, Tan and HCG and at the lower half of DJ's; 64 to 100 % of its
statements in Sections 4 to 9 have a lead-in (Section 4: 76 %), at or above the field's half to three quarters. Three things are missing
compared with DJ, the only long paper: openings that also say where a section's results are used later, a map for
the longest subsection (4.2), and in Appendix A the lead-ins the body has.

One line per section:

- **1 Introduction**: enough (Organization paragraph, as HCG and LS).
- **2 Preliminaries**: enough (a one-line opening is the field's norm for preliminaries: LS "we list the definitions
  and basic facts we need").
- **3 Counting conditions**: enough (the opening announces 3.1 to 3.3; subsections opening with their theorem is
  normal).
- **4 Self-conjugacy and character values**: needs subsection lead-ins: 2 to 3 sentences at the start of 4.2 naming
  its five run-in paragraphs in order and the setting (M) they share; 1 sentence at 4.1 for its four paragraphs; plus 1
  sentence in the opening on where the section is used later (rigidity in Section 8 and A.5, halving in Section 9 and
  A.2, the setting (M) of Ma's lemma in Sections 8, 9 and A.2, A.6), as DJ's openings do. Connecting text between statements: enough. Length (13 pp, 25 statements) is within the field's range for
  a main section (DJ Section 7: 13 pp; LS Section 3: 8 pp); it needs a map, not a move.
- **5 Primes dividing n once**: enough.
- **6 Field descent**: enough (its results are used by no later section, so no forward pointer is due).
- **7 Multipliers**: enough.
- **8 Combining several quotients**: enough for navigation; its problem is content placement (Z7 x Z49, Section 3
  below).
- **9 Constructions**: enough.
- **10 Application to Gordon's table, 11 Lean, 12 Open problems**: enough.
- **Appendix A**: needs connecting text: the rule stated in one sentence in its opening; a 2-sentence lead-in per part
  saying which criteria of the body it sharpens and how (equality case, group shape, finite certificate); a one-clause
  lead-in for the 18 statements that now follow a proof or heading directly.
- **Appendices B, C**: enough (each subsection has a 30 to 466-word lead-in).

## 2. Statement density and where auxiliary lemmas sit

Numbered statements (Theorem, Lemma, Proposition, Corollary, Result, Definition, Example, Remark) per 1,000 PDF words,
body sections without introduction and references; P2's counts from the `.tex`.

| Paper | Sections | Statements | Words | Per 1,000 words | Words per statement |
|---|---|---|---|---|---|
| DJ | 2-8 | 52 | 26,600 | 2.0 | 510 |
| LS | 2-4 | 24 | 6,400 | 3.8 | 270 |
| AGZ | 2-6 | 18 | 5,700 | 3.2 | 310 |
| Tan | 2-6 | 21 | 5,500 | 3.9 | 260 |
| HCG | 2-5 | 22 | 6,300 | 3.5 | 290 |
| **P2** | 2-9 | 101 | 32,300 | **3.1** | 320 |
| P2 by section | 2 / 3 / 4 / 5 / 6 / 7 / 8 / 9 | 12 / 7 / 25 / 11 / 8 / 17 / 9 / 12 | | 5.7 / 3.7 / 3.7 / 3.7 / 3.2 / 2.7 / 1.8 / 2.5 | |
| P2 App. A | A.1-A.6 | 43 | 13,400 | 3.2 | 310 |

At P2's ~510 words per page that is 1.6 statements per page in the body and in Appendix A, against 1.6 to 2.0 for LS,
AGZ, Tan and HCG and 1.0 for DJ. P2 is at the field's typical density; only Section 8 (1.8 per 1,000 words, long
proofs: 236 `.tex` words per proof against 85 to 100 elsewhere) is as discursive as DJ.

Share of text. P2 (`.tex`, math as one token): statements 17 to 32 %, proofs 25 to 43 %, the rest (prose, displays
in prose, examples) 39 to 46 % in Sections 3 to 9; Appendix A 33 / 39 / 28 %. Of the five only Tan and LS mark proof
ends in their text (a filled square, and "2" for LS's box), so only they can be split the same way: Tan Sections 3
to 6 about 21 / 38 / 39 % (its rest includes the 3-page architecture section and the orbit tables), LS Sections 2 to 4
about 40 / 45 / 14 %. AGZ and HCG read, on sample pages, as short statements, long computational proofs and one-line
links ("The same method, with different orbits, may be used for other parameters."). So P2's body carries at least as
much prose as the field; Appendix A carries the least of any part of P2, with half the body's lead-ins (Section 1).

Auxiliary lemmas. In all five they sit in the body, immediately before the statement that uses them, never in an
appendix: DJ Lemmas 2.1, 2.3, 3.1, 4.1, 4.4, 4.5, 6.3, 7.2, 7.4 each precede the theorem that uses them ("Lemma 4.1
implies the following result, due to Davis [10]"); LS Lemma 3.5 ("For completeness, we include a proof here."); Tan
Lemma 2.5 in the preliminaries ("The following elementary observation is used throughout.") and Lemmas 5.1, 5.3
inside Section 5; HCG Lemmas 3.1 to 3.5 open Section 3. P2 does the same in the body (the interval bound before
descent and rigidity; variation along P before the block structure). In Appendix A the auxiliaries also sit with their
user (Propositions A.11 to A.14 on blocks serve the block-structure criterion; Proposition A.22 serves
confinement). Nothing to change here.

## 3. Appendices

### What the five do

| Paper | Appendices | Share | What they hold |
|---|---|---|---|
| DJ (66 pp) | none | 0 % | open problems and later developments are Section 9 (7 pp) |
| LS (22 pp) | none | 0 % | |
| AGZ (12 pp) | none | 0 % | about ten orbit tables in the body; the open cases in Section 5 |
| HCG (18 pp) | none | 0 % | |
| Tan (20 pp) | A, B | ~6 % (420 words, about 1 page) | data a body proof cites: "The six ternary equivalence classes"; "Final orbit vectors for CW(116, 49)". Reproducibility is a body section (Section 7, about 1 page) |

No paper of the five has a theorem or a proof in an appendix, and none has an index. `drafts/comparables.md` adds,
from papers outside the five: Nelson and Swartz (arXiv 2025) about 1/3 appendices, all parameter tables; Tan (DCC
2018) the Strassler table as Appendix A; Goldberger (JACO 2024) two background appendices; Keller (JAR 2022) one
appendix of mathematical detail. The pattern: appendices hold tables and data; theorems stay in the body.

### P2's split

Body (Sections 1 to 12 and end matter) pp. 3-75, 73 pp; appendices pp. 76-118, 43 pp; references pp. 119-124, 6 pp.
So 63 / 37 by pages (and by words, 39,600 / 23,000). The "70/50" of the brief counts references with the appendices.

| Appendix | Pages | Kind | Counterpart in the field |
|---|---|---|---|
| A Further criteria | 76-96, ~21 | 43 statements, 37 proofs | none in the five; their case-specific arguments are the body (AGZ Section 3, Tan Sections 4-6) |
| B Computer searches | 97-99, ~3 | method prose | Tan's Section 7 (in the body, ~1 p) |
| C Tables | 100-111, ~11.5 | C.1 criteria by family 4, C.2 parameters of the new sets 3, C.3 sources for the new sets 4, C.4-C.5 1 | Nelson-Swartz, Tan 2018 (tables); none of the five has a per-set sources ledger |
| D Index of Lean names | 111-118, ~7.5 | index | none; `comparables.md`: formal-proof papers keep the index in the repository (BB(5), ETP, Keller) |

Verdict: 37 % is far above the five (0 to 6 %) and at the level of Nelson and Swartz, whose third is tables. The
share would be normal if the appendices were tables and data. What is unusual is the kind: 21 pages of theorems (A)
and 7.5 pages of index (D). B and C.1 are normal. C.3, C.4 and D are what the field keeps in a repository.

### Appendix A: the rule that actually separates it from the body

The stated rule (opening of A): "criteria with a finite hypothesis that is checked case by case, criteria for narrow
families of groups, and results for single parameter sets. The main text uses only Theorem A.2". Each of the 43 items
checked against it (statement text in `sections/technical.tex`; cases settled from Table C.1, `build/reach.tex`; body
use by `\ref` in `sections/*.tex`):

| Kind | Items (cases settled) | Fits the stated rule |
|---|---|---|
| F: finite certificate in the hypothesis ("suppose that no E ... satisfies", "there are integers w with ...", complete lists) | marked counts (237), coset-type weights (77), blocks on a quotient, alternatives mod p (97), restriction to the fixed subgroup (117), orbit fibres (350), line signs (7), one non-constant coset per line (8), joins 2, 4, 8 (2, 27, 37), kernel of order 2 (23), quadratic Gaussian periods (10) | yes |
| N: a body criterion restricted to a group shape or an equality case | planar zero sets (3, equality in parity), parity from several cyclic quotients (45, equality in Ma) and its corollary, even coset sums (25, Z4 x Z8 x V), one nonzero difference (13, Z_{2^l}), normal form along P (4, c < p^b), pigeonhole / mass / count on Z3^3 (blocks), confinement (32) and levels, integer channels (3), fibre residues (3), differences along an involution (2), coset counts on Z3^2 (14), fixed translate or constant residues (6), channel differences on Zp x Zr (52), halved join (7), normal form over a 2-group (48), even differences on Z2 x V (11), tomography mod 4 | yes ("narrow families"), once "equality case" is added to the wording |
| S: single parameter sets | exponent 27 for (243,242,161) (4), (256,246,182) (4) | yes |
| Misfit | Theorem A.2 minus points for k = v-1: general, closed form, used in the argument after Result 3.7 (Section 3.3); Corollary A.3 full weight (2): closed-form parameter condition on k = v-1, follows A.2; Result A.20 (Leung, Schmidt, Thms. A, B), dagger: a known theorem quoted in full, settles nothing itself, cited in Section 6's text and in Section 11; Proposition A.34 (non-cyclic complements), dagger: generalizes Theorem 8.9, settles no case (Section 11.5) | no |
| Other | Example (n = 464), Example (twist), Remark (Ma along the tower, 2) | with their parts |

What does not separate A from the body:

- **Cases settled.** A has orbit fibres (350), marked counts (237), restriction to the fixed subgroup (117),
  alternatives mod p (97), coset-type weights (77); the body has Johnson's theorem (1), R - N (1), character values (1),
  McFarland's descent (6), the channel of order p (6), Kronecker descent (9), ramified multipliers (10). The criteria of
  A enter about 1,300 case proofs (sum of their "cases settled", with overlaps), about 7 % of the 19,121.
- **Length.** Statements average 66 `.tex` words in A and about 58 in the body; proofs 92 against 85 to 100 (Section 8:
  236).
- **Use by the body.** Only Theorem A.2 is used by a body argument (after Result 3.7), as A's opening says; Result
  A.20 is cited by Section 6's text. No body proof depends on A.

The rule that is actually applied: **the body states the general criteria and everything another section uses; A
states what restricts a body criterion to a group shape, an equality case or single parameter sets, and what needs a
computer-checked finite certificate as hypothesis.** It is applied consistently for 39 of 43 items. Misfits in A: the
four in the table. Misfits in the body, by the same rule:

- **Proposition 8.5 (Z7 x Z49)** with a dagger, Section 8.1 pp. 51-53, about 2 pages: one group, and it settles no
  case (Section 11.5). By the rule it belongs in A.6, or shrinks to a remark.
- The closing paragraph of 8.2 ("Twisted contractions over an elementary abelian 2-group", 205 `.tex` words, no
  statement) defines the join, which only A.6 uses. This one is consistent (the idea in the body, its instances in A)
  and can stay.
- **Section 4's three blocks** (Theorem 4.21, quotients of exponent 2, 4, 3, 654 cases; Corollary 4.7, McFarland's
  descent, 6; Corollary 4.5, character values, 1; together about 2 pp) are general statements with closed-form hypotheses (the exponent block's conclusion is a finite
  condition, as Section 11 notes, but so is that of the slice weights, multipliers for p || n, line tomography and
  Tan's channels, which are body criteria). By the rule they stay in Section 4. Moving them would save about 2 body
  pages, no total pages, and make the rule false.

### Recommendation on Appendix A

**Keep Appendix A, with the rule stated, and move the five misfits.** Folding each part back as a last subsection is
not recommended: it would put about 5 pp into Section 4 (to ~18 pp) and 8 pp into Section 8 (to ~17 pp), mixing
certificate-shaped and group-shape criteria with the general theory the frame wants the body to present, and no
section of the five is that long except DJ's 13-page Section 7, which is one construction family. A reorganization
beyond the misfits is not needed: the per-section parts mirror the body, the body points to them once per section, and
each part restates the body's notation.

Moves (no statement changes):

1. Theorem A.2 and Corollary A.3 (minus points for k = v-1, full weight) to Section 3.3, where A.2 is used; A's
   opening then says "the main text uses nothing from this appendix". About 0.6 pp moved.
2. Result A.20 (Leung and Schmidt) to Section 6 next to the sentence that cites it, or replaced there by the citation
   and half a sentence (writing guide: "No retelling of a cited paper"). Moved: 0.4 pp; cited: saves 0.4 pp.
3. Proposition A.34 (non-cyclic complements, dagger, settles nothing) to a remark after Theorem 8.9, or to Section 12
   as an open direction. Saves about 0.3 pp if shortened to a remark.
4. Proposition 8.5 (Z7 x Z49, dagger, settles nothing) from 8.1 to A.6, or cut to a 4-line remark with the statement
   and the idea of the proof. Body -2 pp; total -1.5 pp if cut to a remark.
5. A's opening rewritten to the rule above (one sentence): "This appendix holds the criteria that restrict a criterion
   of Sections 3 to 8 to a group shape, an equality case or single parameter sets, and those whose hypothesis is a
   finite condition checked by computer (Appendix B)." The Organization paragraph (1.5) can say the same in half a
   sentence.

## 4. Recommendations for the trim and the polish, in priority order

Page effects at ~510 PDF words per page; "body" = Sections 1 to 12. Today: 124 pp (body 73, appendices 43,
references 6). None of these changes a statement.

| # | Change | Evidence | Pages |
|---|---|---|---|
| 1 | Appendix D (index of Lean names) to the data release and repository; Section 11 says in one sentence where it is (the daggers already mark what is not formalized) | none of the five has an index; `comparables.md`: formal-proof papers keep it in the repository | -7 |
| 2 | Appendix C.3 (sources for the new sets) and C.4 (other public sources) to the data release; Section 10 keeps the counts | no sources ledger in the five; AGZ and the table papers print counts and open cases | -4.5 |
| 3 | Proposition 8.5 (Z7 x Z49, dagger, settles no case) cut to a remark of 4 lines, or moved to A.6 | the appendix rule (Section 3 above) | -1.5 (cut); body -2 (move) |
| 4 | The four misfits of Appendix A: A.2 and A.3 to Section 3.3; Result A.20 to a citation in Section 6; A.34 to a remark after Theorem 8.9 | the appendix rule | -0.7 |
| 5 | Appendix A opening: the rule in one sentence; each part A.1 to A.6 a 2-sentence lead-in naming the body criteria it sharpens and how; the 18 statements without a lead-in get one clause | the five: 50 to 75 % of statements have a one-sentence lead-in; A has 58 %, median 6 words before a statement | +0.8 |
| 6 | Section 4: a 2 to 3-sentence map at the start of 4.2, one sentence at 4.1, one forward-pointer sentence in the opening. Section 4's three blocks stay | DJ's openings; the rule keeps general statements in the body | +0.2 |
| 7 | Optional: Appendix C.2 (parameters of the new sets, 3 pp) to the data release, keeping the counts and the cyclic sets in Section 10.3 | Gordon and He-Wu keep per-case lists in repositories | -3 |
| 8 | Wording, to close the rest of the gap to ~100: Section 8 (lowest density, 1.8 statements per 1,000 words, proofs 2.5 times the paper's average length) to ~7.5 pp; Sections 10 and 11 (10.5 pp of prose; Tan's reproducibility section is 1 page, `comparables.md` puts verification sections at a few paragraphs to 3 pp) to ~8.5 pp; Section 7 and Appendix A by shortening proofs that repeat a standard argument (writing guide) | density table, Section 2 above | about -6 (target, not measured) |
| 9 | Optional: table of contents to subsection level, for a paper of ~100 pages | none of the five has one (all 66 pp or shorter) | +1 |

Totals: 1 to 6 give about 124 - 7 - 4.5 - 1.5 - 0.7 + 1 = **111 pp**; with 7, **108**; with 8, **about 102**. The
appendices would then be A (~21 pp), B (3), C.1 (4) and C.2 (3, unless 7): about 30 % of the paper, the Nelson-Swartz
proportion, with A as the only part that has no counterpart in the five. The trim to ~100 pages is reachable without
touching a statement only if items 1 and 2 are accepted: together they are 11.5 of the 24 pages.

Not recommended: folding Appendix A into Sections 3 to 8 (no page gain, Sections 4 and 8 at ~18 and ~17 pp); moving
Section 4's three blocks to Appendix A (no total gain; they are general and would break the rule); more connecting
text in the body between statements (it already has more than LS, AGZ, Tan and HCG).
