# Audit A: the recorded decisions on P2 against the current text (2026-12-03)

Read-only audit. Sources of the decisions: (1) `drafts/review-decisions.md` (with the findings in
`drafts/structure-review.md`), (2) `drafts/fix-plan.md`, (3) `drafts/writing-guide.md`. Checked against the working tree
of `papers/P2` (`main.tex`, `sections/*.tex`, the generated `build/*.tex`, `refs.bib`, `build/main.bbl`, the scripts) and
the text of `build/main.pdf` (built 2026-12-02 22:30, 112 pages). Nothing was edited or built.

How each status was reached: **R** = checked by reading or grepping the current text; **I** = inferred from a record
(handoff, report, open-items) and not re-checked in the text. Sections are numbered as in the current PDF (§2
Preliminaries ... §12 Open problems, Appendices A Further criteria, B Computer searches, C Tables, D Lean index). File
paths are relative to `papers/P2`.

Status words: IMPLEMENTED, SUPERSEDED (by a later decision), PARTLY, OPEN, DEFERRED (to the Introduction/C11, the
trim, the final night or the release), UNCLEAR.

## 1. `drafts/review-decisions.md`

### 1a. Decisions taken one by one, and the MUST findings

| ID | Decision in one line | Status | Where / evidence | Note |
|---|---|---|---|---|
| St1 | One research paper of about 45-60 journal pages (20,000-30,000 words); transfer told compactly; Gordon's table short; verification 2-3 pp; per-case data in the archive | SUPERSEDED | review-decisions.md, "Decisions after the rewrite", first bullet: "about 100 pages, a core of about 60 and appendices of about 40, everything in one paper" | R. PDF now 112 pp (core pp. 3-66, App. A-D pp. 67-106). Compact transfer (Results quoted, "the proof carries over") is done, e.g. `preliminaries.tex:173`, `multipliers.tex:3`. The ~100-page target waits for the trim (handoff: the user does not want to slim yet). |
| St4 (via St1) | Transfer overview with its table moves to the Introduction ("Method: what carries over"); §2 keeps only the identity on G -/+ D | PARTLY / DEFERRED | §2 has no overview; identity is `eq:complement` (`preliminaries.tex:84-87`); the overview waits in `drafts/fix/intro-material.tex`; `introduction.tex:2` holds the label `sec:carryover` with a comment "until C11" | R. The identity is a numbered equation, not the "numbered Lemma" the finding proposed (acceptable). Overview: DEFERRED to C11 (handoff item 7). |
| St2, En1 | Introduction and abstract planned together at C11 (theorems, not counts; 3-5 pp; related work; organization); written by a Fable agent | DEFERRED | handoff item 7 | R. `introduction.tex` is the pre-fix text: Theorem 1.1 is still a count (`introduction.tex:16-20`), three `\subsection*` heads, stale Organization paragraph (`:63-67`), `\lean{...}` name in `:59`. |
| Cv2 | Abstract of 150-200 words with the mathematics (not listed in the batches; covered by St2) | DEFERRED | `sections/abstract.tex` is the old 87-word count abstract | R. C11. |
| St3 | New §2.4 "Multipliers": definition, McFarland's theorem and its quotient form; §7.2 opens with what fails | IMPLEMENTED | `preliminaries.tex:153-209` (Def. `def:multiplier`, Result `res:mcfarland`, Cors. `thm:mcfarland`, `thm:contracted`, element W `eq:w`); §7 opening `multipliers.tex:3-10` | R |
| St7 | CW(195,100) theorem with proof to §4 after Result 4.13; §9.5 cites it and frames DS/CW as special cases; Result 9.1 to §3 or App. A; Remark 9.2 to three sentences; Remark 9.3 (Z7 x Z49) a Proposition-dagger with full proof in the lines section | IMPLEMENTED | `thm:cw195` at `characters.tex:240`, right after `cor:macomb` (:225); §10.6 `census.tex:212-218` ("Difference sets and group-developed weighing matrices are signed difference sets", cites `thm:cw195`); `res:onezero` is Prop. 3.x in §3.3 (`counting.tex:106-108`); "Local and global conditions" paragraph `census.tex:196-204` (4 sentences); `propositiond` `rem:c7c49` at `lines.tex:167` | R. Lean for C112 is on the list (`drafts/open-items.md:12`, item (2)). |
| St9, Cv3 | Unnumbered end matter at C11 before the references: Acknowledgements; Use of AI tools; Code and data availability (from old §10.7); the date | DEFERRED | handoff item 7 | R. `sections/ai.tex` is `\section*{How this work was done}` with `\todo{AI statement...}`, printed in the PDF ("[TODO: AI statement: decided at the end]"). Availability is still the numbered §11.6 (`method.tex:132`). No acknowledgements. `\date` is blanked in `main.tex:13`. |
| St11, Vo1 | Holding block removed: Table 5 dropped, Figure 6 to §9 or the Introduction, heading deleted; TODOs, stale organization paragraph, fold sentence and wrong pointers fixed | PARTLY | Holding subsection and Table 5 gone (no "to be placed"/`tab:known` in `sections/`); fold is a Lemma (`preliminaries.tex:116`) | R. Left: the TODO in `ai.tex:2` (prints); `Figure~\ref{fig:open}` undefined, prints "Figure ??" (`introduction.tex:27`, build log); stale Organization paragraph (`introduction.tex:63-67`). All three wait for C11 (handoff items 4 and 7). |
| Mt10 | Theorem B.12 (block structure at n = p^{2a}) with the identity of Remark B.10 into §4, before Theorem 7.5 uses it | IMPLEMENTED | Lemma `rem:defect` `characters.tex:378` (credit Arasu-Davis-Jedwab at :403), Theorem `thm:block` `characters.tex:408` in §4.2 | R |
| En2 | Dagger convention: one §1 sentence; "proved on paper"/"not in Lean" go; Remark 2.4 a Lemma, 9.3 a Proposition-dagger, 5.9 out, 4.20 deleted, B.2/B.4/B.10 likewise | PARTLY | No "proved on paper"/"not in Lean" anywhere (grep); dagger environments defined `main.tex:46-51`; Lemma `rem:fold` `preliminaries.tex:116`; `rem:c7c49` propositiond; old 4.20, 5.9, B.2, B.4 dropped (map rows `rem:smallexp`, `rem:sliceh`, `rem:planar`, `rem:pdsconverse`), B.10 is Lemma `rem:defect` | R. Missing: the §1 sentence (DEFERRED to C11). The convention is stated meanwhile in §11.1 "Three kinds of claim" (`method.tex:34-36`) and §11.5 lists all daggers (`method.tex:121-124`). |
| En3 | Eight pairs as Result (as published) + "Corollary (the form we use)"; each source's exact statement checked against the source | PARTLY | Pairs: `res:selfconjvalue`/`thm:selfconjvalue` (`characters.tex:86,90`), `res:descent`/`thm:descent` (:111,:122), `res:ma`/`thm:ma` (:187,:204), `res:mcfarland`/`thm:mcfarland` (`preliminaries.tex:167,176`), `res:partial`=`res:exempt` with `thm:exempt`, `thm:partial` (`multipliers.tex:17,37,62`), `res:tan`/`thm:tan` (`lines.tex:280,298`); old 7.1/7.2 is one Lemma `thm:ils` "see Iiams, Liebler and Smith" (`lines.tex:20`) | R for the structure. The ILS pair became one statement under the guide's later rule "One statement per fact ... where the published form could not be read, print our form once with 'see'" (writing-guide.md). Missing: the published statements were not all read: handoff item 5 lists Turyn 1965, McFarland 1990, Ma's thesis, Iiams-Liebler-Smith, Arasu-Ma 1998, Leung-Schmidt 2005 and others as "published form not checked" (I); the user decides (fetch or accept "see"). |
| En5 | Counterexamples to the multiplier theorems as Propositions with the sets printed | IMPLEMENTED | `ex:fmt` (`multipliers.tex:113`, set in Table `tab:fmt` :130), `ex:smt` (:181), `ex:multconj` (:197), `ex:johnsen` (:232) are Propositions with sets and proofs | R |
| Cv7 | All "not opened", "Title to verify", "As cited in" sentences and bib notes go; Davis-Jedwab, Dillon, ALMNR fetched; an agent checks P2's sentences against the texts | PARTLY | No such sentence in `sections/`; the three sources are in `scratch/lit-p2/`; the check is `drafts/source-check.md` | R. Left in print: `refs.bib:544` (`ipatov`) note "As cited in~\cite{arasu-dillon}" prints in the references (`build/main.bbl:244`); it is cited from Table `tab:credits` (`data/existence/credits.tsv:21`). Not printed (uncited): `dissett` "Title to verify" (`refs.bib:657`), `gordon-26` "In preparation ... personal communication" (`refs.bib:633`). The wider rule "read or removed" is handoff item 5 (open, the user decides). |
| Cv28 | "Numerical multiplier" renamed "multiplier up to sign" throughout | IMPLEMENTED | Defined `preliminaries.tex:155-160`; no "numerical multiplier" in `sections/` or `build/*.tex` | R |
| Source check | All corrections and new credits of `drafts/source-check.md` go into the fix pass; FMX 2016 first public record for O34, O35, O36, (399,313,192) and the seven FMX sets: census.py's data, `solutions.md` notes and `credits.tsv` follow | PARTLY | Spot checks done: D1 `constructions.tex:3-4`; D2/D3 (credit out of the heading, "not opened" gone, Dillon `constructions.tex:95`); P2 `characters.tex:403`; P3 `technical.tex:327`; F1 `characters.tex:307`; FMX in `data/census/literature.tsv` (11 rows, 2016) and `tables.tex:29-31` | R for the spot checks; not every item re-checked. Missing: `solutions.md:179` (Z20, O34-O38) still gives the origin "ours (E10)" with no FMX note; `solutions.md:103,149` say "FMX 2015 ... the SDS reading ours". The internal label in `existence.py:54` and `data/existence/methods.tsv` still reads "(FMX 2015)" (X5; not printed). |
| Density/style | EJC LaTeX template; a writing guide of field practice; key equations displayed, credit once, no Lean names or counts in the running text | IMPLEMENTED | `main.tex:4` uses `e-jc.sty`; guide `drafts/writing-guide.md`; see part 3 for the rule-by-rule check | R |
| Appendix order | A further criteria, B searches, C tables, D Lean index (last) | IMPLEMENTED | `main.tex:88-92` | R |
| St5 | §6 splits into §6 Field descent and §7 Multipliers; later sections renumber | IMPLEMENTED | `fielddescent.tex:1`, `multipliers.tex:1`; ToC of the PDF | R |
| St14 | A notation paragraph in §2; few coined terms, each a Definition at first use; no glossary | IMPLEMENTED | §2.1 `preliminaries.tex:6-46`; Definitions `def:sds`, `def:multiplier`, `def:slice` (`primeonce.tex:80`), `def:forced` (`multipliers.tex:425`), `def:channel` (`lines.tex:260`) | R. Some coined terms are still defined in prose (contraction `preliminaries.tex:61`, cross-constant `constructions.tex:14`, join `lines.tex:411`, line tomography `lines.tex:48`); see En9. |
| St10, Ap5 | Appendices before the references | IMPLEMENTED | `main.tex:88-95` | R |
| Cv15 | The 3,098 are "not settled here", classed by the strongest public evidence; "open" means the 934 only; on the list: compile Johnson's 70 Lean proofs, run his 94 replay scripts | PARTLY | §10.5 `census.tex:123-137` (classes by macros `\openClaimLean`, `\openClaimReplay`, `\openClaimSketch`, `\openClaimClaim`, `\unionOpen`; "only these we call open") | R. Missing: the two tasks are on no list (no entry in `drafts/open-items.md`, `roadmap.md`, `state.md`; only "Johnson's 70 not compiled" as a count note in `drafts/open-items.md:7`). The paper says it instead (`method.tex:129-130`, `census.tex:127-128`). The 4ndrxxs sub-class is handoff item 6 (open). |
| Vo8 | AI-written sources cited by posting account or platform + title; one neutral note "generated with AI tools, as stated by the deposit" | IMPLEMENTED | `refs.bib:684,691` (ProofXiv notes by platform/account with the neutral note); `tables.tex:44-45` | R |
| Cv30 | Statements use aa^(-1) = n + mu H; "autocorrelation" as a word; Kronecker delta on single values; no Iverson brackets; [g] only a group element | IMPLEMENTED | `preliminaries.tex:27-31`; no `[g=0]`-type bracket in `sections/` (grep); delta used e.g. `technical.tex:303,559` | R |
| Cv1 | Title decided with the Introduction (C11); today's title is a working title | DEFERRED | `main.tex:56-58` (19-word working title unchanged) | R |
| Cv21 | Figure 1 (contraction on a (6,4,0) set) dropped; figures that stay checked in grey | PARTLY | `figures/contraction.tex` is input nowhere (`grep input{figures` lists halving, ma-noncyclic, lines, sieve) | R for the drop. No record of a grey check of the four remaining figures (grep of `drafts/` finds none except §5's slice figure, itself dropped). |
| En15 | "Theorem (slice congruences)"; "slice lemma" leaves; credit line says what is ours and that rule P was public earlier; box bound a Lemma; the two unnamed construction Theorems get tags | IMPLEMENTED (credit part SUPERSEDED) | `thm:slice` "[slice congruences]" `primeonce.tex:89`; no "slice lemma" (grep); Lemma `prop:box` "[interval bound]" `characters.tex:53`; `thm:rdsminus`, `thm:rdscomb` tagged (`constructions.tex:154,179`) | R. The "what is ours / public earlier" credit line is replaced by the 2026-12-02 credit rule (neutral clause, no priority): `primeonce.tex:146-147,178-179,246-247`. |
| Hd8 | The Introduction's headings decided at C11 | DEFERRED | handoff item 7 | R (`introduction.tex` has three `\subsection*`). |

### 1b. The SHOULD batch (accepted as instructions for the fix pass)

| ID | Decision in one line | Status | Where / evidence | Note |
|---|---|---|---|---|
| St6 | §9 Constructions keeps the construction theorems; the new sets go to the application section; the credit ledger to an appendix | IMPLEMENTED | §10.3 `census.tex:65-83`; Table `tab:credits` in C.3 (`tables.tex:26-37`) | R |
| St8 | §10 in about 5 pp.: table and conventions, results by family, new sets, corrections and v2.0, open cases | IMPLEMENTED | `census.tex` subsections 10.1-10.6; PDF pp. 56-62 | R. 10.6 (DS/CW) is an extra subsection. |
| St12 | Open problems are mathematical questions only; tasks go | IMPLEMENTED | `problems.tex:5-37`: six questions (five kept + `prob:oneminus` from item 3) | R |
| Mt1 | Table 4 (sources for the sets) and priority paragraphs to the tables appendix | IMPLEMENTED | C.3 `tables.tex:26-37` | R |
| Mt2 | Search methods paragraph to the searches appendix, each with a sentence and a reference | PARTLY | B.2 `searches.tex:83-112` describes each method in a sentence | R. References only for Gordon's searches (`[gordon, S5]`) and HiGHS; simulated annealing, alternating projections etc. carry no reference. |
| Mt3 | Table 8 (public sources) to the tables appendix; one related-work paragraph in §1 | PARTLY / DEFERRED | `tab:state` in C.4 (`tables.tex:39-75`) | R. Related-work paragraph: C11 (handoff item 7). |
| Mt4 | One sentence on searches of open cases in §10; the rest into the searches appendix | IMPLEMENTED | `census.tex:135-137`; B.3 `searches.tex:113-164` | R |
| Mt5 | Worked case: keep the half page on which hypothesis fails; cut the run log | IMPLEMENTED | `census.tex:184-194` | R |
| Mt6 | Old §9.5 (other tables, n = 1024): drop or three sentences + supplement; the (4606,1536,512) search a computer-assisted proposition or out | PARTLY | §10.6 `census.tex:212-249` (four paragraphs: DS/CW, RDS(469), other tables, (4606,1536,512), divisible design graphs) and C.5 `tables.tex:80-105` | R. Not cut to three sentences; (4606,1536,512) stays as prose, not a Proposition; the "supplement" option fell with "no supplement" (after-rewrite length decision). The trim proposal (handoff) would cut the DDG paragraph. |
| Mt7 | Remark 5.9 (Z[zeta_h], Butson) cut, or one sentence without footnote | SUPERSEDED, then IMPLEMENTED | After-rewrite decision "one sentence back in Section 5"; `primeonce.tex:139-142` | R |
| Mt8 | The two counting paragraphs of the multiplier section: two sentences each; Table 2 stays | IMPLEMENTED | `multipliers.tex:215-223` (Table `tab:nonmult`), `:267` | R |
| Mt9 | Keep the Lean definitions and the certified case in §11 | IMPLEMENTED | `method.tex:6-86` | R |
| Mt11 | Appendix A says the main text does not depend on it | IMPLEMENTED | `technical.tex:3-7` | R |
| Mt12 | Baumert's method and contraction-then-lift stay in the searches appendix | IMPLEMENTED | `searches.tex:63-82` | R |
| Mt13 | Criteria table: drop "Lean name", consider dropping "Hypothesis" | IMPLEMENTED | `build/reach.tex:5` columns: Criterion, Hypothesis, Settled, Credited, Reach, Only it, Example | R. "Hypothesis" kept (the trim proposal would drop it). |
| Mt14 | Lean map last, as an index | IMPLEMENTED | App. D `sections/appendix.tex` | R |
| Ap1, Ap2, Ap3 | Order A criteria, B searches, C tables, D index; one job per appendix; reference tables together in C (C.1 criteria, C.2 parameters, C.3 sources, C.4 other sources) | IMPLEMENTED | `tables.tex` 5-80 (plus C.5 "Other tables") | R |
| Ap4 | Lean names only in the index and §11's worked example | IMPLEMENTED (Intro DEFERRED) | `\lean{` occurs only in `method.tex` and `appendix.tex` | R. `introduction.tex:59` still prints `\lean{¬ HasSDS (ZMod 140) 80 16}` (C11). |
| Ap6 (TASTE) | arXiv keeps the Lean index and long tables; the cover letter says what can be a supplement | DEFERRED | release (handoff item 10) | I |
| Ap7, Hd10 | Appendix titles: A "Further criteria", B "Computer searches", C "Tables", D "Index of Lean names" | PARTLY | A, B, C as decided (`technical.tex:1`, `searches.tex:1`, `tables.tex:1`) | R. D is still "Statements and their Lean names" (`sections/appendix.tex:1`, written by `appendix.py:276`; PDF ToC). The section PDF sent to the user is already named `P2-D-index-of-lean-names.pdf`. |
| En4 | Hypotheses and conclusions as a mathematician uses them; no conclusions dressed as hypotheses; no "let s be an integer with s^2 = ..." | PARTLY | Fixed in the main text (`thm:halving` `characters.tex:327-341` states the conclusions; old Remark 4.15 dropped) | R. Left in App. A: "let $s$ be an integer with $s^2 = k+\lambda(v-1)$" at `technical.tex:190` (`thm:defect`) and `technical.tex:428` (`prop:modqsplit`); similar "for each $s\ge0$ with $s^2 = ...$" at `:320`, `:617` (s then determined, acceptable). |
| En6 | Results with a proof by us relabelled (Theorem with attribution) | IMPLEMENTED | `thm:wilbrink` Theorem "[Wilbrink, Arasu; for difference sets]" `primeonce.tex:49`; `res:onezero` Proposition; `cor:macomb` Proposition; no Result is followed by a proof (grep) | R |
| En7 | Theorem headings: short name only; credit once in the text after the statement | IMPLEMENTED (minor) | The nine listed statements now have names only (e.g. `thm:parity`, `thm:rigid`, `thm:halving`, `thm:defectmult`, `thm:transfer`, `thm:doubling`) | R. Credit still in a non-Result heading: `res:onezero` "[after Delsarte, Goethals and Seidel, and Arasu, Jungnickel, Ma and Pott]" (`counting.tex:108`), `cor:macomb` "[...; see Turyn ...]" (`characters.tex:225`), Lemma `thm:ils` (`lines.tex:20`), `thm:wilbrink` (as En6 proposed). |
| En8 | No "rule X" labels in names or prose | IMPLEMENTED | No `rule [A-Z]` in `sections/` (grep) | R. The coined names "cube rule" (`characters.tex:549,553`) and "the spike rule" (`technical.tex:1083`) remain (see Hd6, Cv31). |
| En9 | Numbered Definitions for the central notions (SDS, contraction, multiplier, cross-constant, channel) | PARTLY | Definitions: `def:sds`, `def:multiplier`, `def:channel`, `def:slice`, `def:forced` | R. Contraction (`preliminaries.tex:61`) and cross-constant (`constructions.tex:14`) are defined in prose. |
| En10 | Remarks as containers split: 8.5 a Corollary; 4.12 into Example + open question; 9.2, 9.3 as St7 | IMPLEMENTED | `corollaryd` `rem:nl` `constructions.tex:125`; `ex:ma-noncyclic` `characters.tex:437` + `prob:ma` `problems.tex:22`; St7 above | R |
| En11 | No sentences saying what Lean does instead; dagger + note in the index | IMPLEMENTED | No "Lean proves/has/checks" outside §11 (grep); index notes at daggers `appendix.tex:25,95,96,103,110,144` | R |
| En12 | Named statements self-contained; standing hypotheses restated or named | IMPLEMENTED | setting (M) `characters.tex:196-200`, used at :205, :226, :260, :295, :310; (L), (C), (J) in App. A | R |
| En13 | Examples illustrate; no provenance | IMPLEMENTED | grep of all example bodies for first/only/Masselot/Lean/settled finds none | R |
| Hd1 | Numbered subsections; one run-in level (`\paragraph`); no `\emph` run-ins | IMPLEMENTED (Intro DEFERRED) | All heads in §2-§12 and A-D are `\subsection` or `\paragraph`; no `\subsection*` except `introduction.tex:30,56,63` and `ai.tex:1` | R |
| Hd2 | No "The reach of ..." subsections; at most one closing sentence per section | IMPLEMENTED | e.g. `counting.tex:117`, `characters.tex:609`, `lines.tex:414`, `multipliers.tex:503` | R |
| Hd3 | No run-in heads over one to three sentences | IMPLEMENTED | Shortest `\paragraph` block is 4 lines (`preliminaries.tex:97`) | R |
| Hd4 | Headings are noun phrases, not sentences | IMPLEMENTED | ToC and `\paragraph` list | R |
| Hd5 | Vague headings replaced ("Basic identities and contractions", "Vanishing modulo p and Wilbrink's theorem", "The new signed difference sets", "Results by family", "Computer searches", "An example: ...", "Code and data availability") | IMPLEMENTED | `preliminaries.tex:48`, `primeonce.tex:12`, `census.tex:24,65,184`, `searches.tex:1`, `method.tex:132` | R |
| Hd6 | No section titles on coined terms ("Combining several quotients", "Line sums on Z_p^2", "Twisted contractions and Tan's multiplier theorem"); run-in heads get a descriptive phrase | PARTLY | Titles done (`lines.tex:1,13,255`) | R. Run-in heads still on coined terms: "The divided contraction." (`characters.tex:255`), "The cube rule." (`characters.tex:549`), "Joining channels." (`lines.tex:395`), "Joins." (`technical.tex:950`). |
| Cv8 | Non-archival sources acknowledged once (related-work paragraph + appendix table); per-example provenance and footnote 1 out | PARTLY (part SUPERSEDED) | Appendix table C.4 done; no `\footnote` in `sections/`; no provenance in examples | R. The 2026-12-02 credit decision brings one neutral clause back at the statements (see 1c), which supersedes "once only" for statements. The related-work paragraph is C11 (DEFERRED). |
| Cv9 | A citation is not a noun; name the source ("the ProofXiv note [23]") | IMPLEMENTED (minor) | Named in C.3/C.4: `tables.tex:31,41-45,56-74` | R. The neutral credit clauses read "is in~\cite{4ndrxxs}" / "in~\cite[Thm.~1]{proofxiv-b}" without a name (`primeonce.tex:147,179,247`, `counting.tex:34`, `technical.tex:29`, `characters.tex:44`, `constructions.tex:139,213`); grammatical, but the source is not named. |
| Cv10 | Bibliography: full names, one date format, one entry per repository, one journal-name style, published versions, DOIs | PARTLY | Item 4 of the handoff (I) did names and the ProofXiv entries; spot check of `build/main.bbl`: full first names where checked | R. Left: two date formats in print (ISO `2026-11-12` at `main.bbl:156,162,167,172,177,182` against "16 November 2026", "19 November 2026" at `:349,356`); two entries for the same repository `gordon-db` and `gordon-db-0363d5b` (`main.bbl:174,179`); only 4 DOIs in 83 entries. Journal-name style and published versions not checked. |
| Cv11 (TASTE) | Dates "12 November 2026" in prose; commit hashes only in the bibliography or availability | IMPLEMENTED | Prose dates `census.tex:15,21`, `tables.tex:83`; the only hash in text is `method.tex:134` (availability) | R |
| Cv12 | Lean talk only in §11; identifiers only in the index | PARTLY | No `\lean{` and no "Lean proves" outside §11/App. D | R. Left: "Lean's kernel" in App. B (`searches.tex:13,85`); the generated row heads of Table `tab:methods` in §10.3 "Constructions (general theorems in Lean)" and "(Lean checks each set)" (`build/existence-methods.tex`, from `existence.py`); "This theorem is not formalized" in §7 (`multipliers.tex:407`, decided for `rem:johnsonA`). |
| Cv13 | The three kinds of claim defined once and referred to by one word; no stock tags | PARTLY | Defined in §11.1 "Three kinds of claim" (`method.tex:34-41`) | R. Labels E and N are defined again in B.3 (`searches.tex:119`) and in the caption of `tab:smallest` (`census.tex:207`); "computed, not formally verified" twice (`census.tex:55`, `tables.tex:15`). |
| Cv14 | Counts only in the tables, in the text only where the number is the point | IMPLEMENTED | Theory sections §2-§9 and App. A have no count sentence (grep); the one macro count is `\theoremAExcluded` in `rem:johnsonA` (`multipliers.tex:409`), decided | R |
| Cv17 | One caption style; table captions above | IMPLEMENTED | PDF text: all captions "Table N:" / "Figure N:" | R |
| Cv19 | Every table numbered and near its first citation; Figure 6 placed | PARTLY / DEFERRED | All tables have captions | R. `fig:open` is undefined (C11). |
| Cv22 | Forward references cut; search pointers retargeted; one closing pointer per section | IMPLEMENTED | Theory sections point to App. A once each and to App. B for computed claims | R. See part 3 for the search sentences in the theory sections. |
| Cv23 | Said once (SDS definition, Gordon's table, failure of Hall's theorems, identity (1), labels E/N, ...) | PARTLY | Most repetitions gone | R. E/N three times (Cv13); "We have not compiled ..." three times (Vo5). Not every pair checked. |
| Cv25 | No "is ours" | IMPLEMENTED | No "is ours"/"are ours" in `sections/` | R. "ours" as a noun for our results remains in §10/C (`census.tex:59,68,121,192`, `tables.tex:46`), not as a credit marker. |
| Cv27 | Non-standard notions defined before use, one meaning; "Lean's kernel" always; search slices called "parts" | IMPLEMENTED | "Reach", "Only it" defined `tables.tex:9-12`; "parts" `searches.tex:13`, `method.tex:85` | R. In §11 "the kernel" stands alone at `method.tex:71,84,85,105` after "Lean's kernel" at :70 (clear in context). |
| Cv29 | "Order" only for n, groups and elements | IMPLEMENTED (minor) | grep finds no "order" for v | R. `tables.tex:41-42` "the datasets of Masselot, for order at most $36$" (means groups of order at most 36; could say so). |
| Cv31 | Working words replaced (dies, the box, bite, survives/fails, the price, says nothing, ...) | PARTLY | No "dies", "box", "bite", "the price", "survives" as heading | R. "says nothing" remains: `characters.tex:304`, `primeonce.tex:3`, `census.tex:153`. Coined: "cube rule", "spike rule". |
| Cv32 | Attribute theorem to its author and the name to us ("twisted contractions, which we call channels") | IMPLEMENTED | `lines.tex:267`; join `lines.tex:411`; Intro (C11) still says "Tan's multiplier theorem for twisted contractions" (fine) | R |
| Cv33 | No project identifiers in print outside §11 and availability | IMPLEMENTED | grep for N-rows, E-numbers, .tsv/.py/.lean, "P2" outside `method.tex` finds none | R |
| Cv34 | One name per thing ("Gordon's table"; "the repository [x]"); "(SDS)" dropped or used; say once that "a set" means a signed difference set | PARTLY | "which we call Gordon's table" `census.tex:11` | R. "(SDS)" survives in `introduction.tex:4` (C11). "A set" for a signed difference set is used without the stated convention (`census.tex:68,118`, `searches.tex:85,156`). |
| Cv35 | "The analogue of ... does not hold for signed difference sets" | IMPLEMENTED | `multipliers.tex:114,182,198` | R |
| Cv36 | He-Wu's count explained where it first appears | IMPLEMENTED (Intro DEFERRED) | §10.1 `census.tex:18-19` (theirs: by criteria and by constructions) | R. Per handoff item 3 the count is theirs, so no hedge is needed; the Introduction is C11. |
| Cv37 | Section lengths: §1 ~4 pp, §9 ~5, §8 ~5, §6 split | SUPERSEDED | Length decision of 2026-12-02 (about 100 pp) | R. Now §4 12 pp, §7 10 pp, §9 7 pp, §10 6 pp; the trim waits for the user. |
| Vo2 | No ledger tone: dates of searches and pushes out | IMPLEMENTED | No search dates; first-public records only in C.3/C.4 | R |
| Vo3 | No uniform template for every result | IMPLEMENTED | Judged by reading §2, §5, §7, §9 in part | R (sample, not exhaustive). |
| Vo4 | No hedged novelty | IMPLEMENTED | No "to our knowledge", "nowhere", "we found no earlier" (grep) | R |
| Vo5 | Statements of what was not done: do it, or say it once (Limitations) | PARTLY | §11.5 Limitations `method.tex:119-130` | R. Said three times: `census.tex:127-128` ("which we have not compiled", "which we have not run"), `tables.tex:46-47` ("we did not compile ..."), `method.tex:129-130`. The 52+3 cases "in progress" are said once (`method.tex:128`). |
| Vo6 | The paper does not talk about its own rules; one Conventions paragraph | IMPLEMENTED | §11.1 "Three kinds of claim"; no "rule of this paper" (grep) | R |

### 1c. The TASTE batch and the "no change" findings

| ID | Decision in one line | Status | Where / evidence | Note |
|---|---|---|---|---|
| St13 | §3 stays a short section | IMPLEMENTED | `counting.tex` (pp. 8-9) | R |
| St15 | A paragraph on the conventions of verification in §1, with C11 | DEFERRED | Meanwhile in §11.1 (`method.tex:34`); handoff item 7: "one sentence pointing to the conventions in §11.1" | R |
| Hd7 | §10 keeps "Application to Gordon's table"; opening sentence rewritten | IMPLEMENTED | `census.tex:1-7` | R |
| Mt15 | One timed build of the whole library on the final night, its time stated | DEFERRED | Final night (handoff item 9; macro `\buildFullHours` not yet used) | R: §11.3 still gives a lower bound from single builds (`method.tex:95-97`). |
| En14 | One enumeration style (a), (b) | PARTLY | (a), (b) everywhere except `technical.tex:746-747` (`prop:ownership`: (i), (ii)) | R. Also two typographies: `\item[(a)]` and `\item[\textup{(a)}]`. |
| En16 | Equations numbered per section | IMPLEMENTED | `main.tex:52` | R |
| Cv4 | MSC "Primary 05B10; Secondary 05B20, 11R18, 68V20"; keywords add "circulant weighing matrix", "multiplier theorem" | OPEN | `main.tex:54-55`: `\MSC{05B10, 05B20, 68V20}`, keyword comment without the two terms | R. Possibly meant for C11's front matter, but no record defers it. |
| Cv5 | No table of contents in the journal version; PDF title and author set | OPEN (ToC part DEFERRED to release) | `pdfinfo build/main.pdf`: Title and Author empty; no `\hypersetup` in `main.tex` | R |
| Cv18 | Captions say what is shown; definitions to the text or a note | PARTLY | Table captions short; column definitions in text (`tables.tex:9-12`) | R. Figure captions still carry explanation: `figures/halving.tex:29-34` (about 6 lines), `figures/ma-noncyclic.tex:42-46` (states a failure of `thm:ma`), `figures/lines.tex:54-57`. |
| Cv20 | Table columns for the reader: no "Lean name"; "Gordon" as a table note; "Ours" renamed "New here" | PARTLY | "Lean name" gone (`build/reach.tex`); "New here" (`build/existence-credits.tex:6`) | R. Table `tab:methods` (§10.3) still has a "Gordon" column (`build/existence-methods.tex:6`, `existence.py:209`), explained in a note. |
| Cv26 | Standard facts once (the two steps of a multiplier proof among them) | IMPLEMENTED | `preliminaries.tex:199-209` | R |
| Vo7 | Connected exposition; one paragraph of history per family | IMPLEMENTED in §2-§9, PARTLY in B/C | Semicolons per words: §2 12/1657, §4 13/4858, §7 9/4523; App. B 35/1785, App. C 20/800, §10 33/2485 | R (counts; judgment by sample). |
| Hd9, Cv6, Cv24 | Sentence case; numbered citations with locators; "we" | IMPLEMENTED (no change) | throughout | R |
| Cv16 | Reproducibility kept; add the DOI | DEFERRED | `method.tex:139`: "An archived copy with a DOI will be deposited when the paper is released" | R. Release (handoff item 10). |

### 1d. Decisions after the rewrite (2026-12-02 evening)

| ID | Decision in one line | Status | Where / evidence | Note |
|---|---|---|---|---|
| AR1 Length | About 100 pages (core ~60, appendices ~40), one paper, no supplement; trimming where text is not necessary | DEFERRED | 112 pp now (core pp. 3-66); handoff: "The user does NOT want to slim the paper yet"; trim proposal kept in the handoff | R (page count), I (the hold). |
| AR2 Cyclotomic sentence | One sentence after the proof of `thm:slice`: the congruences for coefficients in Z[zeta_h] modulo every prime above p; no Butson claim; no Lean | IMPLEMENTED | `primeonce.tex:139-142` | R |
| AR3 Three small paper-only claims | On the Lean list as one low-priority batch; the paper stays as it is until then | IMPLEMENTED (paper) / OPEN (Lean) | None of the three claims is in the text (the plus-set claim is absent at `thm:pdsconverse`, `technical.tex:35-56`; no general form at `thm:planar`); Lean batch listed `drafts/open-items.md:12` item (6) | R |
| AR4 Johnson's Theorem A | Short remark in §7 after `rem:ramified` (what it says, not verified, four more cases); key lemma and the four cases on the Lean list, HIGH | IMPLEMENTED (paper) / OPEN (Lean) | Remark `rem:johnsonA` `multipliers.tex:395-411`, macro `\theoremAExcluded` = 4 (`data/census/constants.tsv:11`); Lean list `drafts/open-items.md:12` item (1), HIGH | R. `rem:johnsonA` has no row in App. D (remarks are not indexed; handoff item 1 had noted it "to do at item 4"). |
| AR5 Credits to preprints and repositories | One neutral clause at statements with a precursor: Gokanakonda at `thm:rdscomb`(a), `rem:nl`, Turyn j = 1; 4ndrxxs at `thm:slice`, `cor:ruleP`, `thm:ruleR`; ProofXiv at `thm:parity` and others; no dates, no "first" | IMPLEMENTED | `constructions.tex:213` (rdscomb), `:139` (rem:nl), `characters.tex:43-44` (Turyn, H = G), `primeonce.tex:146-147,178-179,246-247`, `counting.tex:33-34` (parity), `technical.tex:29` (planar) | R. The narrative (who first) is for the Introduction (C11). |
| AR6 Signed-Lehmer classification | A Proposition with a dagger in §9.4 (conditions, parameters, proof by the case analysis on cyclotomic numbers of order 8), replacing three sentences | IMPLEMENTED | `propositiond` `prop:lehmer` `constructions.tex:325`; its computation in B.2 `searches.tex:108-112`; index row `appendix.tex:110` | R |

## 2. `drafts/fix-plan.md`

| ID | Decision in one line | Status | Where / evidence | Note |
|---|---|---|---|---|
| FP-D1 | No two-section pilot: §2 written first by the main session, iterated with the user, then the guide fixed from it | IMPLEMENTED | handoff "Where the paper stands": "§2 was iterated with the user and is the accepted standard"; `drafts/writing-guide.md:3-4` | I |
| FP-D2 | After §2, Fable agents write the other sections in waves of at most three, each wave with the user's go | IMPLEMENTED | reports `drafts/fix/s03-report.md` ... `s11-report.md`, `appA1-report.md`, `appA2-report.md`, `appBC-report.md`; `state.md` "Done" entries of 2026-12-02 | I. §10-§12 and Appendices B, C were written by Opus (xhigh), not Fable (`state.md`, 08:30 and 10:40 entries); recorded, so not a deviation from a later rule. |
| FP-D3 | The user reviews each rewritten section as soon as it is done, no waiting for the wave | PARTLY | Section PDFs `build/sections-pdf/P2-02...P2-D...pdf` sent 2026-12-02 | I. handoff: "the user has not given feedback on §3-§12 yet"; listed as optional/open ("the user's own review of the section PDFs"). |
| FP-D4 | Model papers Leung-Schmidt 2016 and Nelson-Swartz 2025 fetched by the user into `scratch/lit-p2/`; the guide waits for them | SUPERSEDED / OPEN | `scratch/lit-p2/` holds ALMNR, Davis-Jedwab, Dillon, FLSS, FMX, Gordon 2022, Lander (partial), Pott; neither model paper | R. The guide was written from the accepted §2 instead (`writing-guide.md:3-5`); handoff: "Optional, open with the user: the two model papers for the guide". |
| FP-0.1 | Freeze: tag `signed-difference-sets/P2-pre-fix`, PDF `build/main-pre-fix.pdf` | IMPLEMENTED | `git tag -l` shows the tag; `build/main-pre-fix.pdf` (1 Dec 21:44) | R |
| FP-0.2 | Statement map `drafts/fix-map.tsv` with every statement's destination; a script checks afterwards that every label is where the map says | IMPLEMENTED | `drafts/fix-map.tsv` (147 rows), `drafts/fix/fixmap.py`; handoff item 4: "the nothing-lost check (all 147 statements and tables of the frozen draft are in the paper or dropped by a recorded decision; `tab:carryover` waits for the Introduction)" | R (file), I (the check's result). |
| FP-0.3 | Work orders per section, items with sources, global items into the guide; coverage check | IMPLEMENTED | `drafts/fix/sNN-order.md`, `items-*.md` (`items-global.md`: 429 items), `workorders.py` | R (files), I (coverage count). |
| FP-0.4 | Writing guide, one to two pages, field practice with examples | IMPLEMENTED | `drafts/writing-guide.md` (117 lines) | R. Quoted examples from the model papers are not in it (FP-D4). |
| FP-0.5 | For each Result/Corollary pair the work order says whether the published statement is at hand; missing ones listed for the user (fetch, or cite through Pott or BJL saying so) | PARTLY / OPEN | Listed in each report ("published form not checked"); handoff item 5 | I. The user's choice (fetch, or accept "see" citations) is open (handoff item 5; `state.md` "Needs the user"). |
| FP-1a | New order of sections with page budgets (main text about 46 EJC pages; A 8, B 3, C 6, D 5) | SUPERSEDED | After-rewrite length decision (about 100 pp, core about 60, appendices about 40) | R. Order implemented (`main.tex:76-92`). Now core pp. 3-66, appendices pp. 67-106. |
| FP-1b | Per section: write, build, mechanical checks (labels; every number a macro; no Lean name, file name or row number in the text; content unchanged against the frozen version), the user reads, fixes, commit | PARTLY | `drafts/fix/check_section.py`; the reports show its runs; part 3 below finds no Lean name, typed count or row number in §2-§12/A-C | R for the mechanical part. "The user reads the pages" is open (FP-D3). "Content unchanged" was checked by the main session line by line for §2-§9 and App. A, in part for §10-§11 (handoff items 2) (I); the refuter check is item 8 (open). |
| FP-1c | Order after §2: §3, §4 then §6, §7 then §8, §9 then A, B then §10 then §11, §12 then C, D, end matter (end matter at C11) | IMPLEMENTED (end matter DEFERRED) | `state.md` Done entries 01:00, 05:40, 08:30, 10:40 | I |
| FP-2a | Assembly: renumbering, cross-references, `main.tex` inputs | IMPLEMENTED | `main.tex:76-92`; one undefined reference left, `fig:open` (C11) | R |
| FP-2b | Scripts writing tables and macros adapted (`appendix.py`, `census.py`, `overview.py`) | IMPLEMENTED (with left-overs) | `build/reach.tex` without the Lean-name column; captions short; handoff item 4 | R. Left-overs in generated text: the "Gordon" column of `tab:methods` (Cv20), the row heads "(general theorems in Lean)", "(Lean checks each set)" (Cv12), "rules B, M, Z" in the Hypothesis column of `tab:reach` (`build/reach.tex:45`), App. D title (Ap7). Stale unused files `build/known.tex`, `build/reach-s3..s7.tex` still contain "proved on paper", "Rule P", "the box" but are not input by `main.tex` (harmless; delete when convenient). |
| FP-2c | Bibliography cleaned (Cv7, the notes, duplicates, the bibliography items of `open-items.md`) | PARTLY | handoff item 4 (no undefined key; ProofXiv by platform; `li-momihara`, `huczynska-kalayci` added) | R/I. Left: the printed `ipatov` note "As cited in" (Cv7); two date formats and the duplicate Gordon repository entries (Cv10). Not checked here: `drafts/open-items.md:38`'s items "McFarland thesis theorem number", "Tan Result 2.3 vs 2.6 in thm:selfconjvalue" (the text still cites `[tan, Result 2.3]` at `characters.tex:86`), "the printed almnr06 note". UNCLEAR whether these were settled: they need a look at the sources. |
| FP-2d | Captions and columns (Cv18, Cv20) | PARTLY | see Cv18, Cv20 | R |
| FP-2e | The map's check | IMPLEMENTED | handoff item 4 | I |
| FP-2f | Page and word counts against the budgets | SUPERSEDED | length decision of 2026-12-02 | R |
| FP-3 | C11: the user and the main session plan the Introduction, abstract and title; a Fable agent writes them | DEFERRED | handoff item 7 | R (intro unchanged). |
| FP-4 | Refuter checks per section; final polish against the guide; the final night (clean timed build, axioms scan, `size.py`, `keycheck.py`); status `checked` | OPEN (planned) | handoff items 8 and 9 | I |
| FP-side | Beside the pass: the ten approved Solutions (Batch11, root build, new baseline tag), the 4ndrxxs result (21 cases), E26's pool, the compute and Lean list | OPEN | handoff item 6; "Beside the paper" (the heavy lane STOPPED by the user on 2026-12-02 about 21:00) | I |
| FP-risk | Statements drifting from Lean: "Corollary (the form we use)" copied from the frozen statement; the refuter compares each with its Lean theorem | PARTLY | Main session checked §2-§9 and App. A against the frozen statements (handoff item 2) | I. The refuter comparison is item 8 (open). Appendix A part 2 rewrote the hypotheses of about eight statements (`drafts/fix/appA2-report.md`); the main session found them equivalent (handoff item 2). |

## 3. `drafts/writing-guide.md` (rules for §2-§12 and Appendices A-C)

Greps run on `sections/{preliminaries,counting,characters,primeonce,fielddescent,multipliers,lines,constructions,census,method,problems,technical,searches,tables}.tex`
and on the generated tables they input (`build/reach.tex`, `build/existence-*.tex`, `build/tab-smallest-open.tex`) and
the figures. Comment lines (`%`) are ignored. The Introduction, abstract and `ai.tex` are out of scope (C11).

### 3a. The requested greps, every hit

| Pattern | Hits in §2-§12, A-C | Verdict |
|---|---|---|
| Lean names (`\lean{...}`) outside §11 and App. D | none (only `method.tex` and `appendix.tex`) | clean. Out of scope: `introduction.tex:59`. |
| The word "Lean" outside §11 | `searches.tex:13` "Lean's kernel checks in parts", `searches.tex:85` "Lean's kernel checks it"; generated `build/existence-methods.tex` row heads "Constructions (general theorems in Lean)", "Known constructions ... (Lean checks each set)" (Table `tab:methods`, §10.3) | 4 hits (App. B and a §10 table). |
| "formalized"/"not formalized" outside §11 | `multipliers.tex:407` ("This theorem is not formalized", in `rem:johnsonA`, decided AR4); `census.tex:5,20` ("by a formalized theorem"); `census.tex:202` (`rem:c7c49` "which is not formalized"); `census.tex:223` (RDS(469) "This argument is not formalized", decided in handoff item 3); `census.tex:229`, `tables.tex:83` (computational proofs: "the criterion is formalized"); `searches.tex:73` ("This is formalized for cyclic groups only"); `searches.tex:117` | §10, App. B, App. C only, plus the decided remark in §7. The guide's "nothing else in the text says what is or is not in Lean" is kept in §2-§9 and App. A. |
| Counts typed as numbers instead of macros (theory sections and §10-C prose) | none: all multi-digit numbers outside math are dates, citation locators, or the worked Lean example in §11 (`method.tex:58,81,111`) | clean |
| Count sentences after results in theory sections ("settles N cases") | none; one macro count `\theoremAExcluded` in `rem:johnsonA` (`multipliers.tex:409`), decided | clean |
| "is ours" / "are ours" | none | clean. "ours" as a noun for our results: `census.tex:59,68,121,192`, `tables.tex:46`. |
| "rule P/Q/R/W/D/T/E" | none in `sections/`; in the printed criteria table: "rules B, M, Z" (`build/reach.tex:45`, Hypothesis column of `thm:block`) | 1 hit (generated table). Coined names with "rule": "cube rule" (`characters.tex:549,553`), "the spike rule" (`technical.tex:1083`). |
| "the box", "box bound" | none in `sections/` or `build/reach.tex` | clean (stale, not input: `build/reach-s4.tex:13-14,34`) |
| "proved on paper", "not in Lean" | none | clean (stale, not input: `build/known.tex:37`) |
| Iverson brackets `[g=0]` and the like | none | clean |
| "open after this paper" | none ("open after He and Wu" is the decided term) | clean |
| `\subsubsection` | none | clean |
| Em dashes (`---`, `—`) | none in prose; `---` as the empty-cell mark of the criteria table, 47 times (`build/reach.tex`, explained in its note), and once in `sections/appendix.tex:121` (App. D, out of scope) | table placeholder only; no em dash in running text |
| "dies", "bite", "the price", "survives", "the repair" | "survives" once, `searches.tex:71` ("If no choice survives the level $d = v$"), in App. B describing a search | 1 hit (search description, acceptable) |
| "says nothing" (Cv31) | `characters.tex:304`, `primeonce.tex:3`, `census.tex:153` | 3 hits |
| "reach", "sieve" | "Reach" as a defined column of `tab:reach` (`tables.tex:11`, `build/reach.tex`); `fielddescent.tex:200` "reach" as an ordinary verb; "sieve" only in macro names and the label `fig:sieve` (not printed) | clean in prose; "Reach" kept as a defined table column |
| Project identifiers (row numbers, E-numbers, file names, "P2") outside §11 | none | clean |
| `\footnote` | none | clean |
| Dates of searches, "posted", "first public", "we found no", "in print" | "first public record" only in C.3/C.4 (`tables.tex:29,47`); "in print" in `tables.tex:28` ("a construction ... in print") | clean (appendix tables, as decided) |
| "let $s$ be an integer with $s^2 = \dots$" (En4) | `technical.tex:190`, `technical.tex:428` | 2 hits (App. A) |
| Enumeration styles other than (a), (b) | `technical.tex:746-747` ((i), (ii) in `prop:ownership`) | 1 hit |

### 3b. The guide's rules, one by one

| ID | Rule in one line | Status | Where / evidence | Note |
|---|---|---|---|---|
| G1 | The reader knows the field and not Lean; the formalization has one section | IMPLEMENTED | 3a, rows 1-3 | R. Exceptions listed in 3a (App. B, §10 table heads). |
| G2 | Short opening (2-4 sentences): what the section proves and what is new; no pointer list, no counts, no "is ours" | PARTLY | Good: §2, §3 (`counting.tex:3-6`), §5 (`primeonce.tex:3-10`), §10 | R. Longer openings with lists of section pointers: §6 (`fielddescent.tex:3-15`, 6 sentences), §8 (`lines.tex:3-12`, 6 sentences with four pointers), §7 (`multipliers.tex:3-10`, 5 sentences). Judgment call; the guide says it is practice, not a rule. |
| G3 | Numbered subsections with noun-phrase titles; one run-in level (`\paragraph`); no unnumbered subsections; no "The reach of" endings | IMPLEMENTED | heading list (all `\subsection`/`\paragraph`) | R. Coined run-in heads: see Hd6. |
| G4 | One object or step per paragraph | IMPLEMENTED (sample) | read §2, §5, §7.2, §9.1, §10 | R, by sample only. |
| G5 | Budget counted in words | SUPERSEDED | length decision of 2026-12-02 | R |
| G6 | Result = known theorem as published with the source in its heading, no proof by us, one sentence that the proof carries over | PARTLY | No Result is followed by a proof (grep); carry-over sentences e.g. `preliminaries.tex:173-175`, `multipliers.tex:3-5`, `primeonce.tex:244` | R. "As published" not verified for the sources never read (handoff item 5). |
| G7 | Our results: Corollary/Lemma/Proposition/Theorem with a short descriptive name, never a project label | IMPLEMENTED | statement list | R. Names with the word "rule": `thm:cube` "[cube rule]", `prop:spike` "[the spike rule]". |
| G8 | Hypotheses, then conclusions; no conclusions as hypotheses; no "let $s$ be an integer with $s^2 = \dots$" | PARTLY | `technical.tex:190`, `:428` | R |
| G9 | A named statement is readable alone (standing hypotheses restated or named) | IMPLEMENTED | settings (M), (L), (C), (J) | R |
| G10 | The dagger: non-formalized statements use the `...d` environments; nothing else says what is in Lean; more general than formalized means dagger | PARTLY / UNCLEAR | Daggers: `rem:pds`, `thm:lineblocks`, `rem:c7c49`, `rem:nl`, `prop:lehmer`, `prop:amnoncyclic`, all listed in §11.5 | R. Hits of "not formalized" in prose: 3a row 3. UNCLEAR: Remarks carry mathematical claims outside the convention (which covers only Theorems, Propositions, Lemmas, Corollaries, Results, `method.tex:35`): `rem:wilbrinkquot` (`primeonce.tex:64`, formalized, has index row `appendix.tex:63`, cited from `multipliers.tex`), `rem:matower` (`technical.tex:213`, formalized, index row `appendix.tex:120`, a criterion in the table), `rem:ramified` (`multipliers.tex:387`, a claim with an argument, no index row: whether it is formalized cannot be told from the paper; needs the Lean library or the s07 report). En10 ("a remark carries no result that is cited later") argues for making the first two Propositions/Corollaries. |
| G11 | Mathematical content of a statement unchanged unless the work order says so; every frozen label kept or its fate in the map | PARTLY | map check done (handoff item 4); main session's line-by-line check of §2-§9 and App. A (handoff item 2) | I. The refuter check statement-against-Lean is item 8 (open). |
| G12 | The paper's own notions as numbered Definitions at first use; few coined terms | PARTLY | see En9, St14 | R |
| G13 | Enumerations (a), (b), (c) | PARTLY | `technical.tex:746-747` | R |
| G14 | An Example illustrates with its computation; no provenance | IMPLEMENTED | see En13 | R |
| G15 | Notation: $aa^{(-1)} = n+\mu H$; Kronecker delta; no Iverson brackets; $[g]$ only for group elements | IMPLEMENTED | see Cv30 | R |
| G16 | "Order" means n, or the order of a group or element, never v | IMPLEMENTED (minor) | `tables.tex:41-42` "for order at most $36$" (groups of order at most 36) | R |
| G17 | No proof of a known theorem; one or two sentences on what the signed case changes | IMPLEMENTED | no Result has a proof; Corollaries of Results have short proofs (e.g. `preliminaries.tex:181-189`) | R |
| G18 | A hypothesis is written once (named settings) | IMPLEMENTED | settings (M) `characters.tex:196`, (L), (C), (J) in App. A | R |
| G19 | One statement per fact | IMPLEMENTED | e.g. `thm:ils` single Lemma; `res:partial` serves two Corollaries | R |
| G20 | No description of how a criterion is run as a search in the theory sections | PARTLY | One-sentence search descriptions with a pointer to App. B: `characters.tex:176-180`, `characters.tex:290-291`, `lines.tex:47-49`, `lines.tex:323-326`, `lines.tex:391-393`, `multipliers.tex:86-88` | R. Each is one sentence; arguably allowed as "the pointer to the searches appendix" of a computed claim. |
| G21 | No retelling of a cited paper where citation and half a sentence suffice | IMPLEMENTED (sample) | e.g. Johnsen's four conditions `multipliers.tex:227-231` are needed for `ex:johnsen` | R, by sample. |
| G22 | One example per theorem | UNCLEAR | Not counted exhaustively; no theorem with two examples seen in §3-§5, §7 | R (sample). |
| G23 | Proofs paced like the field's; key equation displayed; no explanation of what the reader knows | IMPLEMENTED (sample) | read proofs in §2, §5, §7.2, §9.1 | R, by sample. |
| G24 | Counts leave the running text | IMPLEMENTED | 3a | R |
| G25 | Credit once at the statement; no "is ours", "posted first", dates of searches; non-archival sources not cited in theory sections | IMPLEMENTED (last clause SUPERSEDED) | 3a; the 2026-12-02 credit decision (AR5) puts one neutral clause for preprints and repositories at the statements: `counting.tex:33-34`, `characters.tex:43-44`, `primeonce.tex:146-147,178-179,246-247`, `constructions.tex:139,213`, `technical.tex:29` | R |
| G26 | No project vocabulary (file names, row numbers, "the sieve", "reach", "dies", "the box"; survives/fails/repair headings); "a theorem fails" said of its analogue | IMPLEMENTED (minor) | 3a | R. "says nothing" 3 times; "rules B, M, Z" in `tab:reach`; "Reach" kept as a defined column. |
| G27 | Computed claims said once in the field's way with a pointer; stock tags not repeated | PARTLY | "computed, not formally verified" at `census.tex:55` and `tables.tex:15`; labels E/N defined in §11.1, B.3 and the caption of `tab:smallest` | R |
| G28 | A proof never needs a forward reference; at most one closing pointer per section to App. A | IMPLEMENTED (pointers) / UNCLEAR (proofs) | one `app:technical` pointer per theory section (`counting.tex:117`, `characters.tex:609`, `primeonce.tex:264`, `fielddescent.tex:206`, `multipliers.tex:503`, `lines.tex:414`) | R for the pointers. Forward references inside proofs were not searched one by one. |
| G29 | Voice: "we", present tense, connected; no colon/semicolon chains; no repeated template | IMPLEMENTED in §2-§9, PARTLY in §10, B, C | semicolon counts in 1c (Vo7) | R (counts and sample). |
| G30 | A source is cited only if read; otherwise quote through a source at hand with "see", or mark it in the report | PARTLY | "see" citations throughout; the unread sources are listed in the reports | I. handoff item 5 (the user decides); the printed `ipatov` note "As cited in" (Cv7). |
| G31 | Each writer's report in five parts | IMPLEMENTED | `drafts/fix/s03-report.md` ... `s11-report.md` (s11 covers §11 and §12), `appA1-report.md`, `appA2-report.md`, `appBC-report.md`; §2's record `s02-preliminaries.md` | R (files exist; contents read for s04 headings and s11 opening only). |

## 4. Counts

Counted over the rows of parts 1-3 (a row with two IDs counts once; "X (part Y)" counts as X).

| Status | Rows | Of which from 1 / 2 / 3b |
|---|---|---|
| IMPLEMENTED | 95 | 66 / 10 / 19 |
| PARTLY | 43 | 27 / 6 / 10 |
| DEFERRED | 11 | 10 / 1 / 0 |
| SUPERSEDED | 7 | 3 / 3 / 1 |
| OPEN | 4 | 2 / 2 / 0 |
| UNCLEAR | 1 | 0 / 0 / 1 |
| Total | 161 | 108 / 22 / 31 |

Five PARTLY rows are partly DEFERRED to C11 (St4, St11/Vo1, En2, Mt3, Cv19); their missing part is the Introduction.
The 3a grep table is not counted (it is the evidence for 3b).

## 5. What needs action (not IMPLEMENTED or SUPERSEDED), shortest form

Open now, outside C11 and release (could be done in the polish or by the user):
- Cv7, G30: `refs.bib:544` (`ipatov`) prints "As cited in [arasu-dillon]"; the unread sources (handoff item 5) need the user's call.
- Cv10: printed bibliography mixes ISO dates and "16 November 2026"; `gordon-db` and `gordon-db-0363d5b` are two entries for one repository; few DOIs.
- Source check: `solutions.md:179` (Z20) origin still "ours (E10)", `solutions.md:103,149` say "FMX 2015"; FMX 2016 is the first public record (needs the user, solutions.md).
- Cv15: "compile Johnson's 70 Lean proofs, run his 94 replay scripts" is on no list.
- Ap7/Hd10: App. D title "Statements and their Lean names" (`appendix.py:276`), decided "Index of Lean names".
- Cv20: "Gordon" column of `tab:methods` (`existence.py:209`), decided as a table note.
- Cv12: "Lean" in App. B (`searches.tex:13,85`) and in the row heads of `tab:methods`.
- Cv4: MSC without Primary/Secondary and 11R18; keywords lack "circulant weighing matrix", "multiplier theorem" (`main.tex:54-55`).
- Cv5: PDF metadata Title/Author empty.
- En4, G8: "let $s$ be an integer with $s^2 = \dots$" at `technical.tex:190,428`.
- En9, G12: contraction and cross-constant defined in prose, not as Definitions.
- En14, G13: (i), (ii) at `technical.tex:746-747`.
- Hd6: run-in heads on coined terms: "The divided contraction." `characters.tex:255`, "The cube rule." `:549`, "Joining channels." `lines.tex:395`, "Joins." `technical.tex:950`.
- Cv31: "says nothing" at `characters.tex:304`, `primeonce.tex:3`, `census.tex:153`; "rules B, M, Z" in `build/reach.tex:45`.
- Cv13, G27: E/N defined three times; "computed, not formally verified" twice.
- Vo5: "we have not compiled/run" said three times (`census.tex:127-128`, `tables.tex:46-47`, `method.tex:129-130`).
- Cv34: "a set" for a signed difference set without the stated convention.
- Cv18: long figure captions (halving, ma-noncyclic, lines).
- Cv21: no record of the grey check of the four figures.
- Mt2: search methods in B.2 without references (annealing, projections).
- Mt6: §10.6 not cut to three sentences; (4606,1536,512) prose, not a proposition (now tied to the trim).
- G10: Remarks with formalized results (`rem:wilbrinkquot`, `rem:matower`) and `rem:ramified` (formalization status UNCLEAR) sit outside the dagger convention.
- G2, G20: long openings of §6, §7, §8; one-sentence search descriptions in §4, §7, §8 (judgment).
- FP-2c: `open-items.md:38` bibliography items (McFarland thesis theorem number, Tan Result 2.3 vs 2.6, almnr06 note) not verified here.
- FP-D3: the user's review of the section PDFs (§3-§12) not given.
- FP-0.5, En3, G6: published statements of the classical Results not all read (handoff item 5).
- G11, FP-1b, FP-risk: statement-against-Lean refuter check (item 8).

Deferred on purpose:
- C11 (handoff item 7): St2/En1, Cv2, Cv1, Hd8, St9/Cv3, St15, St4 (overview), St11/Vo1 (TODO in `ai.tex`, `fig:open`, Organization), En2 (§1 sentence), Mt3 (related work), Cv19 (`fig:open`), FP-3.
- Trim: AR1 (about 100 pages; the user does not want to slim yet).
- Final night (item 9): Mt15 (timed full build), FP-4 (with item 8).
- Release (item 10): Cv16 (DOI), Ap6 (cover letter), Cv5 (ToC for the journal version).
- Beside the paper (item 6): FP-side (ten Solutions, baseline, 4ndrxxs sub-class, E26).
