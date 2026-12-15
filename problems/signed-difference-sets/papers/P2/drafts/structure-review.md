# P2 structure and conventions review (2026-12-01)

Read as a referee for Des. Codes Cryptogr., J. Combin. Des., J. Algebraic Combin. or Electron. J. Combin. would; the
mathematics is not checked. Basis: `main.tex`, `sections/*.tex`, `refs.bib`, `build/main.pdf` (85 pp., built
2026-12-01 19:14; page numbers are the PDF's), `frame.md` (top part). Nothing was edited or built.

Ranks: **MUST** a referee would object; **SHOULD** clearly better; **TASTE**. "Pending" marks a point the roadmap
already lists (its steps C11, B2); it is ranked as it would be if the PDF went out today.

Finding IDs: St structure, Hd headings, Mt main text or appendix, Ap appendices, En environments, Cv conventions,
Vo voice. They have two letters so that none reads as a claim, experiment or row ID of the project.

Sizes (PDF): main text pp. 2–54 (53 pp.), references 54–57, appendices 57–85 (29 pp.). Main text: 22 theorems,
7 propositions, 1 lemma, 4 corollaries, 20 Results, 21 remarks, 18 examples, 0 definitions; Appendix B: 38 more numbered
statements. 16 tables, 7 figures, 86 references.

Papers compared (structure read by `drafts/structure-study.md` or by this review): Gordon, *Signed difference sets*,
DCC 91 (2023), about 10 pp.: Introduction, Simple examples, Residue SDS, Prime pair SDS, Computer searches, Noncyclic SDS,
Data availability; one table, one figure; Theorem/Proposition/Lemma/Corollary only. Baumert–Gordon (8 pp., the table of
open cases in the introduction). Gordon, *On difference sets with small λ* (8 pp., bulk counts in one sentence, only
survivors tabulated). Arasu–Gordon–Zhang (15 pp., one proposition per case, searches in prose). Tan, DCC 2018 (26 pp.,
known results as "Result 2.x", the table in Appendix A). Leung–Ma–Schmidt 2014 and Leung–Schmidt 2005 ("Result" for
known theorems). He–Wu (about 20 pp., Table 1 in the introduction: type, result, idea, cases).

## 1. Overall structure

| # | Finding | Where | Why (convention) | Fix | Rank |
|---|---|---|---|---|---|
| St1 | The paper is three papers in one: theory (§2–§8.4), the state of a table with priority accounting (§8.5, §9), a formalization report (§10, App. A). 85 pp. | whole | Comparable papers: Gordon 2023 10 pp.; AGZ 15; He–Wu 20; Tan 26; Leung–Schmidt 18. DCC and JCD rarely take 85 pp.; JACO and EJC do, but a referee will still ask what can go. Census papers print survivors and counts and leave the per-case record to the database (Baumert–Gordon; Gordon 2021). | Choose the venue first. One paper: main text ≤ 40–45 pp. by moving §8.5's tables, §9.3, most of §9.4's searches and worked case, §9.5 and the Lean index to appendices or a supplement (findings Mt1–Mt6). Fallback a referee may ask for: Paper I theory and constructions; Paper II the table and the formalization. | MUST (DCC, JCD); SHOULD (EJC, JACO) |
| St2 | The Introduction is one page and stale: no statement of the mathematical results; Theorem 1.1 is a count; "Section 2 … collects the known results we use" and "Section 10 describes the searches" are no longer true; the criterion cited as Theorem 5.3 is Corollary 5.4; Figure 6 is cited here and printed on p. 41. Pending (C11). | §1, p. 2 | An introduction of a paper this size is 3–5 pp.: background, main results as theorems, method, related work, organization. He–Wu and Baumert–Gordon put the summary table in the introduction; Tan states the results there. | As `frame.md` plans, plus: state the mathematics as Theorems A–D (what carries over and what fails, with the counterexamples; two or three new criteria in full; the constructions; the family table with counts). Census numbers in prose and a table (En1). | MUST |
| St3 | "Multiplier" is defined in §6.2 (p. 21) but used from p. 9 on: the rigid-images paragraph (Result 6.7), Result 5.2 ("2 a multiplier in the sense of Result 6.7"), Corollary 5.6's search (Result 6.3), the quotient form of Wilbrink (Result 6.10); the proof of Theorem 6.2 uses Result 6.9, which comes two pages later. | §4.1, §5, §6.1 | Preliminaries hold every definition and standard tool used across sections; multipliers are one (AGZ §2 "Group rings and multipliers"; Tan §2–§3). A statement may not use a term defined later. | Move the definition of a multiplier and McFarland's theorem with its quotient form (Results 6.7, 6.9) to a new §2.4 "Multipliers". §6.2 then opens with what fails. | MUST |
| St4 | §2.4 "How classical arguments transfer" is an overview ("a guide to the proofs, not a theorem") inside Preliminaries, with four run-in heads and about 25 forward references; its last part repeats what the Introduction (planned) and §6 say about the failures. | §2.4, pp. 4–6 | Preliminaries: definitions and quoted tools. An overview with forward references belongs to the Introduction, where forward references are normal. `frame.md` puts it in §2; the convention says §1. | Move the principle, Table 1 and "what fails, what is open" to the Introduction ("Method: what carries over"). Keep in §2 only the identity (1) as a numbered Lemma on G ∓ D, since later proofs cite it. | SHOULD |
| St5 | §6 does three jobs (field descent; multiplier theorems with the counterexamples; orbit counting) in 8 pp.; §6.2 alone is 5 pp. with four run-in heads and holds the paper's main negative result. | §6, pp. 19–27 | The result a specialist looks for first (Hall's theorems fail) should be findable in the table of contents. | After St3: §6 "Field descent"; §7 "Multiplier theorems" with numbered subsections: results that carry over; counterexamples to the First and Second Multiplier Theorems; the multiplier −1; multiplier theorems via G − D; orbit counting. | SHOULD |
| St6 | §8 does two jobs: construction theorems (8.1–8.4, 4.5 pp.) and an inventory of sets found by search with credits and priority (8.5, 4 pp., Tables 3–4). | §8.5, pp. 35–39 | "Constructions" promises theorems. Gordon 2023 separates "Computer searches" from the construction sections. | §8 keeps 8.1–8.4. "The new sets" (Table 3 and one paragraph) goes to the application section; Table 4 and the priority paragraphs to an appendix (Mt1). | SHOULD |
| St7 | Results with proofs sit in the application section: Theorem 9.4 (no CW(195,100)), announced in the Introduction; Remark 9.3 (no SDS with n = 196 in Z7 × Z49), a nonexistence theorem as a five-step sketch; Remark 9.2(a), a lemma; Result 9.1, a criterion. | §9.3–§9.5, pp. 43–49 | Theory sections state and prove; the application section applies. A reader looking for the CW(195,100) proof will not look under "Difference sets and weighing matrices" in a census section. | Theorem 9.4 to §4.2, after Result 4.13 (whose text already says "this is the argument that excludes CW(195,100)"). Result 9.1 to §3 or the appendix of further criteria. Remark 9.3: a Proposition with a full proof in the lines section, or out of this paper. Remark 9.2: three sentences. | MUST |
| St8 | §9 does five jobs (the table; the sieve; other sources and who was first; the open cases with searches and a worked case; other tables) in 10 pp. with 14 run-in heads; it is longer than any theory section. | §9, pp. 40–50 | Baumert–Gordon: one section "Constructing the tables" and one table of open cases with a Reference column. AGZ §5: a few paragraphs and the open table. None has a subsection on who was first or a table of rival sources. | §9 in about 5 pp.: the table and conventions; results by family (Table 6, Figure 7); the new sets; corrections and comparison with version 2.0; the open cases (types, smallest cases). The rest moves (Mt3–Mt6). | SHOULD |
| St9 | "How this work was done" is a TODO; no acknowledgements; no data and code availability statement (it is inside §10.7); no declarations. | p. 54 | Springer (DCC, JACO) and Wiley (JCD): AI tools are not authors and their use must be declared; funding and competing-interest declarations; a data availability statement (Gordon 2023 has one). EJC: "If you obtained any proof using AI, do not proceed unless you rewrote the proof in your own words and can vouch for every step." | Unnumbered sections before the references: Acknowledgements; Use of AI tools (which tools, for what: proof search, code, formalization, drafting; what the author checked); Code and data availability (from §10.7). The text must not contradict the vouching (Cv7). | MUST |
| St10 | The references stand before the appendices. | pp. 54–57 | amsart, Springer, Wiley and EJC all put appendices before the references. | Move `\bibliography` to the end. | SHOULD |
| St11 | A holding subsection prints in the PDF: "Known results (from Section 2; to be placed in their families)" with Table 5 and Figure 6. Pending (C11). | pp. 39–41 | Draft scaffolding. | Delete the heading. Table 5 (known results with Lean names) repeats the Results and the Lean index: drop it; the family table replaces it. | MUST |
| St12 | §11 mixes mathematical problems (1, 2, 3, 7, 8) with tasks (4 "a Lean proof and these tests are open work", 5 "to compile them … is open work", 6, 9, 10). The paper ends on a to-do list. | §11, pp. 53–54 | "Open problems" lists mathematical questions (3–6 of them). | Keep 1, 2, 3, 7, 8, each as a question. Tasks go to one "further work" sentence in the formalization section or out. Title "Concluding remarks and open problems" if a closing paragraph is added. | SHOULD |
| St13 | §3 is 1.5 pp. with two theorems. | §3 | Thin, but a distinct method family, and short sections are common. | Keep. It can also take Result 9.1 (St7). | TASTE |
| St14 | Missing: a list of the coined terms and notation. The paper introduces about 30 names (box, slice, channel, join, owner, reach, rule P …). | — | At 85 pp. with private vocabulary a reader needs one place to look a term up. | A half-page "Notation and terminology" table at the end of §2, and fewer coined terms (Cv31). | SHOULD |
| St15 | Order of the last sections (application, formalization, open problems) is right; §9 uses "certificate", "test", "Lean theorem of a case" before §10 defines them. | §9, §10 | Acceptable if the Introduction has a short paragraph on the conventions of verification. | Put that paragraph in §1 (frame item 6). | TASTE |

## 2. Headings

| # | Finding | Where | Why (convention) | Fix | Rank |
|---|---|---|---|---|---|
| Hd1 | Four heading levels made in five ways: numbered `\section`; numbered `\subsection` (33); unnumbered `\subsection*` (8: three in §1, five "The reach of …"); run-in `\subsubsection*` (34 in the main text, 17 in the appendices); and `\emph{…}` run-ins as a further level (about 30: "Difference sets." in §2.3, "Coprime cases." in §9.4, "The theorem." in §10.3). §2.3 uses `\emph` run-ins where §2.4 uses `\subsubsection*`. | whole | At most: numbered sections, numbered subsections, one run-in level, each made one way; subsections of one section all numbered or all unnumbered. | `\subsection` always numbered; `\subsubsection*` for a run-in topic of several paragraphs; `\emph` run-ins only for the steps of a proof and the items of a list. | SHOULD |
| Hd2 | "The reach of …" closes §3–§7 as an unnumbered subsection: one paragraph each that points to Table 16 and lists the Appendix B items. The opening paragraph of each section has the same pointer. | pp. 7, 16, 19, 27, 31 | Mixed numbered and unnumbered subsections; a heading over a pointer. | Delete the five headings; one closing sentence per section ("Further criteria of this family are in Appendix A.x") or nothing. | SHOULD |
| Hd3 | Run-in heads over one to three sentences: "The data file" (one sentence), "Who was first" (three), "The flow", "Which tests to run first", "A difference set with n = 1024", "Joins", "Searches for a set". | §7.2, §9, App. C | A heading governs a unit of several paragraphs. | Merge into the neighbouring text. | SHOULD |
| Hd4 | Headings that are sentences or narrative: "How classical arguments transfer", "What a classical proof uses", "Character arguments transfer verbatim", "Nonnegativity returns only through G ∓ D", "What fails, and what is open", "What survives", "What fails", "The repair: nonnegativity through G − D", "Why they are open", "What is checked", "What the check caught", "How this work was done". | §2.4, §6.2, §9.4, §10 | Headings are noun phrases that name the content. | "From difference sets to signed difference sets"; "Results that carry over"; "Counterexamples to the First and Second Multiplier Theorems"; "Multiplier theorems via G − D"; "Classification of the open cases"; "The formal statement and the trusted base"; "Errors detected by the formal check"; "Use of AI tools". | SHOULD |
| Hd5 | Vague headings: "Basic facts" (2.2), "The classical results" (5.1), "The sets found" (8.5), "Settling the cases" (9.2), "Our searches", "A worked case", "Reproduction". | — | A heading should tell a specialist what is there. | "Basic identities and contractions"; "Vanishing modulo p and Wilbrink's theorem"; "The new signed difference sets"; "Results by family"; "Computer searches"; "An example: (45, 33, 2)"; "Code and data availability". | SHOULD |
| Hd6 | Section and subsection titles built on coined terms: "Lines and channels" (§7), "Channels and joins" (7.2); run-in heads "Ma at its edge", "The box bound", "Rigid images", "The divided contraction", "The cube rule". | ToC | A specialist scanning the contents cannot tell what §7 is. Coined names are fine for theorems, not for the only signpost. | §7 "Combining several quotients": 7.1 "Line sums on Z_p²", 7.2 "Twisted contractions and Tan's multiplier theorem". Run-in heads: add the descriptive phrase ("Ma's lemma at the bound p^b ≤ 2c"). | SHOULD |
| Hd7 | The built PDF titles §9 "The status of Gordon's table"; the source says "Application to Gordon's table"; the opening sentence ("This section reports where Gordon's table stands") fits the old title. | p. 40 | — | Keep "Application to Gordon's table" (it matches the frame: the table is the testbed) and rewrite the opening sentence. | TASTE |
| Hd8 | The Introduction has three unnumbered subsections. | §1 | A 4-page introduction is usually numbered 1.1–1.5 or has no heads. | 1.1 Signed difference sets and Gordon's table; 1.2 Main results; 1.3 Method; 1.4 Formal verification; 1.5 Related work and organization. | TASTE |
| Hd9 | Capitalization is sentence case throughout, also in theorem names. | whole | Consistent. | Nothing to do. | — |
| Hd10 | Appendix titles: "Technical criteria" (every criterion is technical); "Searches and the parameters of our sets" (two things joined by "and"); "Statements and their Lean names"; "The criteria and their reach" ("reach" is a private term). | App. A–D | — | "Further criteria"; "Computer searches"; "Tables"; "Index of Lean names" (Ap1–Ap4). | SHOULD |

## 3. Main text or appendix

| # | Block | Where | Judgement and why | Fix | Rank |
|---|---|---|---|---|---|
| Mt1 | Table 4 "Known constructions and frameworks behind our sets, and our part", with the paragraphs "As to priority" and "The parameters" | §8.5, pp. 37–39 (2.5 pp. of table) | Appendix. A per-set credit ledger is reference material; the main text needs one paragraph and Table 3. | To the tables appendix, next to Table 15. | SHOULD |
| Mt2 | The paragraph listing the search methods (transfer, orbit set, channel join, norm-equation lists, block structures, spectral annealing, iterated projections, inertia-descent ansatz …) | §8.5, pp. 35–36 | A dozen private method names in one paragraph, none explained or referenced. A referee wants each described or none named. | To the searches appendix with a sentence and a reference each (simulated annealing, alternating projections …), or cut to Table 3's row labels. | SHOULD |
| Mt3 | Table 8 (public sources), "Gordon's update", "Who was first", "The data file" | §9.3, pp. 44–45 | Appendix or supplement. No comparable paper prints a table of rival sources with posting dates in the body. | One related-work paragraph in §1; the table to the tables appendix. | SHOULD |
| Mt4 | "Our searches": labels E and N, Table 10, kernel-time estimates, the cross-check against Johnson's sets | §9.4, pp. 46–47 | Appendix. It reports work on cases the paper does not settle, and Appendix C ("Searches on the open cases") says it again. | One sentence in §9 (searches on so many open cases found no set; see the searches appendix); the rest merges into that appendix. | SHOULD |
| Mt5 | "A worked case" | §9.4, pp. 47–48 (1 p., about 30 numbers) | Useful, but half of it is a log of search runs (node counts, seconds). | Keep the half page that says which hypothesis of each tool fails; cut the run log. | TASTE |
| Mt6 | "Other tables: computational proofs" (Table 12) and "A difference set with n = 1024" | §9.5, pp. 49–50 | The text itself says "not checked in Lean", "we claim none as a new result", "we have not determined, entry by entry, whether a published theorem gives them", "only the second program ran". A referee will say: a result or not. | Drop from this paper (send the corrections to the tables' maintainer, or write a separate note), or three sentences and a supplement. The (4606, 1536, 512) search: a conventional computer-assisted proposition, or out. | SHOULD |
| Mt7 | Remark 5.9 (the slice lemma over Z[ζ_h], Butson Hadamard matrices, a GitHub footnote, "public, though not yet reviewed") | §5.2, p. 19 | Off the paper's subject, unproved here, resting on an unreviewed repository. | Cut, or one sentence without the footnote. | SHOULD |
| Mt8 | The counting paragraph before Table 2 (13 numbers on numerical multipliers) and the one after Example 6.17 | §6.2, pp. 23–24 | Main text, but as a ledger it buries the point. | Two sentences each; Table 2 stays. | TASTE |
| Mt9 | The Lean definitions `IsSDS`, `HasSDS`, the certified case, the axioms output | §10.1, §10.3 | Main text. This is the trust anchor (Hales et al. print the formal statement in a section of its own). | Keep. | — |
| Mt10 | Theorem B.12 (block structure at n = p^{2a}) with the identity of Remark B.10 | App. B, p. 63 | Main text: the proof of Theorem 7.5 rests on it ("is as in Theorem B.12"). A main-text proof may not depend on a later appendix theorem. | Move B.12 and the identity to §4.2 (new, general, short proof), or move Theorem 7.5 to the appendix. | MUST |
| Mt11 | Appendix B as a whole: 38 numbered statements in 15 pp. (the main text has 34 new ones) | pp. 60–75 | Appendix is right: certificate templates and single-case criteria. But a referee cannot check 15 pp. of them. | Say in its opening that the main text uses none of it (after Mt10) and that it documents the formalized criteria behind the counts. For a journal it is the first candidate for an online supplement. | SHOULD |
| Mt12 | Baumert's method; contraction, then lift; Table 14 (finite tests) | App. C.1 | Appendix is right. | Keep; retarget the pointers (Cv22). | — |
| Mt13 | The reach table (Table 16, 5 pp., 8 columns) | App. D | Appendix is right. The columns "Lean name" and "Hypothesis" repeat App. A and the statements. | Drop "Lean name"; consider dropping "Hypothesis". | SHOULD |
| Mt14 | The Lean map (3 pp.) | App. A | Appendix, last (Ap1), or a supplement for a journal. | See section 4. | SHOULD |
| Mt15 | §10.4 (size of the check), §10.6 (key check) | pp. 52–53 | Main text is fine at this length. "We have no log of one build of the whole library from scratch" is a gap to close, not to print. | Run the build once and state its time (the roadmap's final night). | TASTE |

## 4. Appendix order and titles

The reorder under consideration (technical criteria, searches, reach, Lean map last) is right. Reasons and refinements:

| # | Finding | Why (convention) | Fix | Rank |
|---|---|---|---|---|
| Ap1 | The Lean map is first, directly after the references. | Appendices follow the order of use: what continues the mathematics first, lookup tables after, an index last. The Lean map is an index: nobody reads it linearly, and its rows point forward to Appendices B and C. Appendix B is the first appendix the text sends the reader to for content (p. 7). | Order: A Further criteria (now B); B Computer searches (now C.1); C Tables; D Index of Lean names (now A). | SHOULD |
| Ap2 | Appendix C holds two unrelated things (searches; the parameter table). | One appendix, one job. | Split: the searches become Appendix B; the parameter table joins the other tables. | SHOULD |
| Ap3 | Reference tables are spread over §8.5 (Table 4), §9.3 (Table 8), App. C.2 (Table 15) and App. D (Table 16). | Reference tables belong together. | Appendix C "Tables": C.1 the criteria by family and their counts (now D); C.2 the parameters of the new sets; C.3 sources for the new sets (Table 4); C.4 other public sources (Table 8). | SHOULD |
| Ap4 | Lean names are printed in three places: in the running text (98 in the main text, 34 of them in §6), in App. A, and in the last column of Table 16. | One place for an identifier. In a combinatorics journal that place is an index or the repository. | Names only in the index (and in §10's worked example); the text carries a marker (Cv12). | SHOULD |
| Ap5 | Appendices after the references (St10). | — | References last. | SHOULD |
| Ap6 | For a journal, the Lean index and tables C.2–C.4 are supplementary material. | EJC takes separate appendix files; Springer and Wiley take electronic supplementary material. | Keep them in the arXiv version; say in the cover letter what can be a supplement. | TASTE |
| Ap7 | Titles (Hd10). | — | A "Further criteria"; B "Computer searches"; C "Tables"; D "Index of Lean names". | SHOULD |

## 5. Statement environments

"Result" for a quoted theorem is standard in this subfield (Schmidt; Leung–Ma–Schmidt 2014, "Result 1.1 (First
multiplier theorem)"; Tan, "Result 2.x"); Gordon and Arasu–Gordon–Zhang write "Theorem" with the author in the text
instead. Keeping "Result" is right. The numbering (one counter per section for all environments) is standard. The
problems are elsewhere:

| # | Finding | Where | Why (convention) | Fix | Rank |
|---|---|---|---|---|---|
| En1 | Theorem 1.1 is a count of cases of a repository commit "settled here", with citations as nouns ("the cases of [36] that remain open after [47]"). | p. 2 | A theorem is a mathematical statement that stands without a dataset version. Baumert–Gordon, Gordon 2021 and AGZ give such counts in prose and tables; He–Wu in a table. | Prose and the family table. The numbered theorems of the Introduction are mathematical. | MUST |
| En2 | "Remark (proved on paper)" and "This is not in Lean": Remarks 2.4, 4.20, 5.9, 9.2, 9.3 in the main text, B.2, B.4, B.10 in App. B. | whole | The convention is the reverse: a written proof is the standard, formal verification the extra. A remark is an aside; a claim with a proof is a Lemma or Proposition. Remark 9.3 is a theorem with a proof sketch; Remark 2.4 a lemma with its proof. (Some are stale: the fold has a Lean name on p. 49.) | One sentence in §1: "All numbered Theorems, Propositions, Lemmas, Corollaries and Results are formalized in Lean, except those marked †." Then: 2.4 a Lemma (with its source); 9.3 a Proposition† with a full proof, or out; 5.9 out; 4.20 deleted. | MUST |
| En3 | A known theorem is printed in the shape the formalization proves, and the published statement follows as "Remark (proved in [..])": 4.3/4.4, 4.5/4.6, 4.8/4.9, 6.7/6.8, 6.10/6.11, 6.12/6.13, 7.1/7.2, 7.6/7.7. "Result 4.8 (Ma's lemma)" is a consequence of Ma's lemma; Result 6.12 has hypotheses (L, conditions (1), (2)) that no source has; "(proved in …)" as a remark title reads as if the remark were proved there. | §4–§7 | A Result quotes the theorem as published (specialized if needed, saying so); what the paper derives from it is a Corollary or Lemma. Schmidt, Leung–Schmidt and Tan do this. Specialists know these theorems and will object to reshaped statements under the original authors' names. | Result = the published form, with "the proof carries over to signed difference sets" where §2.4 says so. Then "Corollary (the form we use)" = the formalized statement. The pairs become Result + Corollary; the remarks go. `frame.md`'s rule "every numbered statement says exactly what Lean proves" changes to: every statement without † is formalized, the Result in the form of its Corollary. | MUST |
| En4 | Statements shaped by the formal statement: conclusions as hypotheses (Theorem 4.14 "Let k′ ≥ 0 and λ′ be integers with 4k′ = k + λ and 2λ′ = λ", with Remark 4.15 explaining that "they always exist"; the same in Theorem 8.8); "let s be an integer with s² = k + λ(v − 1)" (6.20, 7.3); "for s′ = s or s′ = −s and some residue 0 ≤ t₀ < q" (4.2); "Let D be a signed difference set … Then D does not exist" (B.1). | §4, §6–§8, App. B | A theorem states hypotheses and conclusions as a mathematician would use them: "Then 4 divides k + λ, λ is even, and G/⟨h⟩ has a signed difference set with parameters (v/2, (k + λ)/4, λ/2)." | State the mathematics; note the difference of the Lean statement in the Lean index. Remark 4.15 then disappears. | SHOULD |
| En5 | The counterexamples to the multiplier theorems are Examples that name Lean identifiers and do not show the sets: "the signed difference set … of `SetRows.N31752.isSDS`" (6.14–6.17). | pp. 23–24 | They are among the main results, and a counterexample to Hall's theorem must be checkable from the paper. Example 8.11 does it right for (25, 12, 1). | Propositions ("The First Multiplier Theorem fails for signed difference sets: …") with the set printed (plus and minus elements, or orbit representatives); long ones in a numbered appendix table or an archived file cited by DOI. | MUST |
| En6 | Results that carry a proof by the author: Result 5.2 with "Proof for signed difference sets"; Result 4.13 followed by "Indeed, …"; Result 4.1 with "an elementary proof"; Result 9.1 "whose Lean proof is ours". | pp. 8, 11, 16, 43 | A Result has no proof. What the paper proves is a Theorem or Proposition with the attribution in its name: "Theorem 5.2 (Wilbrink, Arasu; for difference sets)". | Relabel these; keep "Result" for statements used as quoted. | SHOULD |
| En7 | Theorem headings carry the credit: 3.1, 4.7, 4.14 (three lines), 6.20, 6.21, 7.8, 8.1 (three lines), 8.8 (three lines), Remark B.10. The sentence after the statement gives the same credit again. | — | The optional argument is a short name or a source: "Theorem 4.14 (Halving)". | Names only; credit once, in the text after the statement. | SHOULD |
| En8 | Double names with internal labels: "(large primes; rule P)", "(slice weights; rule W)", "(a multiplier theorem for p ∥ n; rule R)", "(forced cosets; rule Q)", "(line signs; rule D)", "(…; rule T)", "rule E". 18 uses of "rule X". | §5, §6.3, App. B | Lettered rules are project labels; a reader cites "Corollary 5.4". | Descriptive name only; refer by number. | SHOULD |
| En9 | No Definition environment is used (it is declared). The object of the paper and about 15 coined notions are defined in running text (contraction, coset sums, slice, forced, free, cross-constant, channel, join, owner, numerical multiplier, case, reach). | whole | He–Wu and Tan give the central definitions as numbered Definitions; a term defined mid-paragraph on p. 29 cannot be found again. | Definition 1.1 (signed difference set); numbered Definitions for contraction, multiplier, cross-constant, channel. | SHOULD |
| En10 | Remarks as containers: 4.12 (two paragraphs, a display, an open question), 8.5 ("an infinite family": a Corollary of Result 2.5 and Polhill's theorem), 9.2 (a lemma, a computation, a contrast), 9.3 (a theorem, its proof, its priority, its status). | — | A remark is short and carries no result that is cited later. | 8.5 a Corollary with attribution; 4.12 split into the Example and the open question of §11; 9.2, 9.3 as in St7. | SHOULD |
| En11 | Sentences in or after statements that say what Lean does instead: "Lean proves the bound without characters" (proof of 8.2); "Lean has the counts of forms only as the hypothesis" (7.2); after Theorem 7.5 "Lean proves the fibre relations with the maps ψ_L and the inversion identity of the case as hypotheses". | §7, §8 | The last one says the printed theorem is not what was formalized, against the paper's own rule; a referee will ask which it is. | The † marker and a note in the Lean index; no such sentences in proofs. | SHOULD |
| En12 | Statements that are not self-contained: "In this setting let n ≠ 0" (4.2); "Under the hypotheses of Result 4.8 (so p ∤ \|K\|)" (4.10, 4.13, 4.17, 4.18, B.11). | §4 | A named result that others will cite must be readable alone. | Restate the standing hypotheses in 4.2, 4.10 and 4.18; chains by reference are fine in the appendix. | SHOULD |
| En13 | Examples (18 in the main text) are mostly "There is no signed difference set with parameters …", as in He–Wu. Each also carries provenance: "the smallest case that only Theorem 3.4 excludes among the criteria of Table 16; Lean settles it by a direct check; [23, Thm. 3.1] gives another proof …; settled first … in Masselot's census". | 3.3, 3.5, 4.16, 4.24, 5.5, 5.8, 6.5 | An example illustrates the theorem. | Keep the computation; drop the provenance (Cv8). | SHOULD |
| En14 | Enumerations in statements: "1., 2., 3." (4.18, 4.19, 4.21, 8.7, 8.8), "(a), (b), (c)(i)(ii)" (8.1), "(1), (2)" (6.12), "(a), (b)" (9.2). | — | One style, in parentheses: (i), (ii) or (a), (b). | Unify. | TASTE |
| En15 | Names against kinds: "Theorem 5.3 (the slice lemma)"; "Proposition 4.2 (box bound)" is a two-line inequality; Theorems 8.6, 8.7 have no name. | — | — | "Lemma 5.3 (slice lemma)" or "Theorem 5.3 (slice congruences)"; 4.2 a Lemma. | TASTE |
| En16 | Equations are numbered (1), (2), (3) through the whole paper. | — | At this length readers expect (2.1). | `\numberwithin{equation}{section}`. | TASTE |

## 6. Conventions a newcomer misses

### Front matter

| # | Finding | Where | Why (convention) | Fix | Rank |
|---|---|---|---|---|---|
| Cv1 | The title has 19 words on three lines and names four things. | p. 1 | Titles in the field are short: "Signed difference sets" (Gordon), "Group invariant weighing matrices" (Tan), "The field descent method" (Leung–Schmidt), "New nonexistence results on circulant weighing matrices" (AGZ). | For instance "Signed difference sets in abelian groups: nonexistence criteria, constructions and a formally verified census". | TASTE |
| Cv2 | The abstract (87 words) gives counts and Lean, no mathematics: not that Hall's multiplier theorems fail, not one new criterion, not the range of the table. Pending (C11). | p. 1 | An abstract states the results a specialist would cite. Gordon 2023: 78 words, all mathematics. | The frame's plan (150–200 words): the object; what carries over and what fails; two new criteria in words; the constructions; the counts with the range of v; CW(195,100); Lean. | SHOULD |
| Cv3 | `\date` and the AI statement are TODOs. | pp. 1, 54 | — | Before anything goes out (St9). | MUST |
| Cv4 | MSC "05B10, 05B20, 68V20" without primary and secondary. | p. 1 | amsart: `\subjclass[2020]{Primary 05B10; Secondary 05B20, 11R18, 68V20}`. | Add "Primary/Secondary"; 11R18 (cyclotomic fields) fits §4–§6. Keywords: add "circulant weighing matrix", "multiplier theorem". | TASTE |
| Cv5 | Table of contents on the title page, introduction from p. 2. | p. 1 | Fine for an 85-page arXiv paper; journals drop it. PDF metadata (title, author) are empty. | Remove the page break for a journal; set `pdftitle`, `pdfauthor`. | TASTE |

### Citations and bibliography

| # | Finding | Where | Why (convention) | Fix | Rank |
|---|---|---|---|---|---|
| Cv6 | Numbered citations with locators ("[40, Lemma 1.1]") throughout. | — | Field standard, and better than most. | Keep. | — |
| Cv7 | The text says of cited sources that they were not read: "We did not open these two papers and state their content from secondary sources" (p. 32); "we quote the first from the second, not having opened it" (p. 35); bibliography [11] "not opened (paywalled), stated in akks10 and arXiv:1711.02502"; [29] "Title to verify"; [51] "As cited in [6]". | §8, refs | A referee stops here. An author vouches for what is cited; EJC's AI policy says so in words. "Cited in [6]" is accepted only for a source that cannot be obtained. | Read Davis–Jedwab, Dillon and ALMNR (the roadmap lists them as fetches), or remove the sentences that describe them. Clean the bibliography notes. | MUST |
| Cv8 | Unrefereed and non-archival sources run through the mathematics: Zenodo datasets, GitHub repositories (one under a pseudonym, one only as a footnote URL), two ProofXiv notes whose listed authors are AI systems, and "[38] In preparation; title provisional (personal communication)". They appear in theorem discussions, examples and footnotes of §3–§9; "posted", "before ours" and "public record" occur 15 times, "no public evidence" 19 times. | §3–§9 | Such sources are acknowledged once, in a related-work paragraph and a table. A personal communication is cited in the text ("D. M. Gordon, personal communication, November 2026"), with permission, not as a bibliography entry with an invented title. | One paragraph "Related and concurrent work" in §1; one appendix table (now Table 8); remove the per-example provenance and footnote 1. | SHOULD |
| Cv9 | Citations as the subject of a sentence, standing for the AI-authored notes: "[42, Thm. 1], which obtained it independently"; "[23, Thm. 3.1] gives another proof"; "the example of [42]"; Table 8 rows "[23]", "[42]" beside rows with names. | pp. 6–7, 45 | A citation number is not a noun; a source needs a name in the text. | "the ProofXiv note [23]"; the same in Table 8. | SHOULD |
| Cv10 | Bibliography: surnames without first names ([31] "Feng, Momihara", [48] "Hollon, Rangaswamy, and Setlur", [71] "Miller"); an internal key in print ("akks10"); dates in two formats ("2026-11-12", "16 November 2026"); arXiv numbers for some published papers only; no DOIs; journal names written out where amsplain expects the Mathematical Reviews abbreviations; four entries for Gordon's repositories, two of them the same repository at two commits; [31] and [71] cited as preprints (check for published versions). | pp. 54–57 | A referee reads the bibliography as a sample of the care taken. | Full names; one date format; one entry per repository with the versions in the note; journal abbreviations or full names, one of the two; published versions. | SHOULD |
| Cv11 | Dates in the text in two formats: "2026-11-12" (pp. 36, 38, 39, 81) and "12 November 2026" (pp. 41, 49); commit hashes in running text (p. 41, p. 53). | — | Prose: "12 November 2026". Hashes belong in the bibliography entry or the availability statement. | Unify. | TASTE |

### Computer results and Lean results

| # | Finding | Where | Why (convention) | Fix | Rank |
|---|---|---|---|---|---|
| Cv12 | Lean is the grammatical agent of the mathematics: "Lean proves", "Lean checks", "Lean has", "Lean states", "Lean takes … as a hypothesis", "Lean first settled that case with", about 60 times; on pp. 3–39, 51 mentions of Lean and 64 Lean identifiers. | §2–§8 | Mathematics papers that report a formalization present the mathematics as usual and give the formalization one section and one pointer scheme. To a combinatorics referee "Lean proves this for all p and j (`General.cyclo_cert`)" in the middle of Ma's lemma is noise. | One sentence of convention in §1; the † marker for exceptions; identifiers only in the index; Lean talk only in §10. | SHOULD |
| Cv13 | Stock labels repeated word for word: the tags "computed" and "not checked in Lean" about 15 times each; "our search found none, but we have no proof that none exists" 5 times; the labels E and N defined three times (§9.4, §10.2, App. C). | §4–§9 | AGZ §5 and Gordon 2023 §5: "An exhaustive computer search shows …", with the algorithm, the software and the running time, said once. | Define the three kinds of claim once (formalized; computed and exhaustive; heuristic search, no claim) in §1 or §10.2 and refer to them by one word. | SHOULD |
| Cv14 | A count sentence follows almost every result: "It settles 57 cases" (26 such sentences on pp. 3–39; "settle" 74 times), some as sums ("settle 28 + 12 + 3 + 9 + 132 cases"). Table 16 has the same numbers. | §3–§8 | He–Wu: the counts once, in Table 1. Gordon 2021: one sentence for 50,000 cases. | Counts in the family table and Table 16 only; in the text only where the number is the point. `frame.md` keeps "the one-line count sentences after the theorems"; convention says the table is enough. | SHOULD |
| Cv15 | "Open" is redefined: "By the rule of this paper a case is settled only when Lean has checked it, so all of them are open here, whatever other sources say"; "for 52 more a Lean file for the case exists that is not yet part of the library; they are open here". The headline "3,098 cases remain open" (p. 2) then includes cases decided elsewhere, 91 of them by Lean proofs that were not compiled here. | §1, §9.4, p. 45 | In the field a case is open when no proof or construction is known. A specialist reads 3,098 as that number. | Call the 3,098 "not formally verified here" and split it once: decided elsewhere with a proof or set that can be checked; claimed elsewhere without evidence; open in every source (934). Finish or omit the 52 + 3 cases in progress. | SHOULD |
| Cv16 | Reproducibility is well done: pinned versions, tag and commit, the trusted base stated, a check that statements match table entries, a DOI planned. | §10 | Matches the practice of Keller, Kepler, empty hexagon. | Keep; add the DOI. | — |

### Figures and tables

| # | Finding | Where | Why (convention) | Fix | Rank |
|---|---|---|---|---|---|
| Cv17 | Two caption styles and two positions: floats have "Table 8. …" (small capitals), generated and long tables "Table 2: …"; Table 1's caption is below the table, the others above. | pp. 5, 24, 36–39, 45, 78, 81 | One style; table captions above, figure captions below. | Give `longtable` and the generated tables the amsart caption format; move Table 1's caption up. | SHOULD |
| Cv18 | Captions that define columns or state results: Table 8 (5 lines), Table 6, Table 16's 7-line legend, Figure 3 (about 130 words), Figure 2 (about 100). | — | A caption says what is shown; definitions go in the text or a note under the table. | Shorten; move the column definitions into the paragraph that introduces the table. | TASTE |
| Cv19 | An unnumbered table (open cases by order, p. 45); Table 4 runs over three pages of main text; Figure 6 is cited on p. 2 and printed on p. 41. | — | Every table is numbered and stands near its first citation. | Number or merge the p. 45 table into Table 9; Mt1; the roadmap's step C11. | SHOULD |
| Cv20 | Table 16 has 8 columns with wrapped monospace; Table 3 has a column "Gordon", Table 4 a column "Ours". | pp. 36–39, 81–85 | Columns for the reader, not for the ledger. | Drop "Lean name" (Ap4); fold "Gordon" into a table note; rename "Ours" to "New here". | TASTE |
| Cv21 | Figure 1 illustrates the contraction (the image of D in Z[G/N]) on a (6, 4, 0) set. | p. 4 | A specialist skips it; it does no harm. Figures 6–7 use colour: check that they read in grey. | Keep if space allows. | TASTE |

### Forward references and repetition

| # | Finding | Where | Why (convention) | Fix | Rank |
|---|---|---|---|---|---|
| Cv22 | Forward references by volume: §2.4 about 25; "Table 16 in Appendix D" 20 times; Appendix B 14 times on pp. 3–39; "(Section 10)" 14 times on pp. 3–39 for searches that are described in Appendix C (stale target; the roadmap has it). Results used before they are stated: St3, Mt10. | — | Forward references are for the Introduction and for "see also"; a proof never needs one. | St3, St4, Mt10; retarget the search pointers and say it once per section. | SHOULD |
| Cv23 | Said more than once: the definition of a signed difference set (§1, §2.1, §2.3, §9.1, §10.1); Gordon's table and He–Wu's "four general obstructions and three constructions" (§1 and §9.1, nearly the same words); the failure of Hall's theorems (§2.4, §6 opening, §6.2 opening, "What fails"); identity (1) (§2.4 and "The repair"); the labels E and N (three times); "numerical multiplier" defined twice (pp. 23, 39); the (9, 8, −1) example (§2.4, Example 4.11, Remark 4.12, §11); the seven groups of order 243 (Example 8.3, §11); "Lean checks each set directly" six times in §8; the opening and closing paragraphs of §3–§7 (same two sentences each). | — | Say it once, where it belongs, and refer back. | Covered by St4, Hd2, Cv13; one sweep for the rest. | SHOULD |

### Voice and level of explanation

| # | Finding | Where | Why (convention) | Fix | Rank |
|---|---|---|---|---|---|
| Cv24 | "We" by a single author. | — | Standard in mathematics. | Keep. | — |
| Cv25 | "Ours" as a credit marker: 45 times in the main text ("Both are ours", "The proposition is ours", "Only this reading is ours", "our part", "we count none of them as ours", "that case is Gordon's"). | whole | Novelty is claimed once, in the Introduction's list of results, and is shown by the environment (Result against Theorem). Elsewhere: the precursor, cited. | Delete "is ours". Keep "For difference sets this is [..]" and, where needed, "the extension to λ ≠ 0 is new". The frame's rule "marked as ours" is met by the environment. | SHOULD |
| Cv26 | Standard facts explained: characters and Fourier inversion (§2.1, fine, short); the two steps of a multiplier proof told three times (§2.4, §6.2 opening, "The repair"); Figure 1. | §2, §6 | Specialists know these; once is enough. | Once, in §1 or §2. | TASTE |
| Cv27 | Non-standard notions used without a definition or defined late: reach, credited, only it, sieve (§3 uses "reach", §9.2 defines it); certificate, test, row, leaf, complete test; "slice" in two senses (a slice of D in §5; a slice of a search tree in §10.3 and App. C); "kernel" in two senses (Lean's kernel, "kernel time"; the kernel of a homomorphism in §7 and App. B); "budget for the deviation", "lattice closing", "spectral decision", "its twin", "stored sets" (479 against 481 sets), "the integer form". | §3–§10 | A term is defined before use, once, and has one meaning. | The terminology table (St14); "Lean's kernel" always; another word for search slices ("parts"). | SHOULD |

### Terms, notation and private labels

| # | Finding | Where | Why (convention) | Fix | Rank |
|---|---|---|---|---|---|
| Cv28 | "Numerical multiplier" is defined as a t with D^(t) = ±[g]D (pp. 23, 39). | §6.2, §8.5 | The term is taken: a numerical multiplier is a multiplier of the form x ↦ tx, as opposed to a general group automorphism (Lander; Beth–Jungnickel–Lenz). Every multiplier in this paper is numerical in that sense. | "Multiplier up to sign" (or "signed multiplier"). | MUST |
| Cv29 | "Order" means v ("cases of order at most 36", "by order", "at this order"; pp. 7, 36, 39, 41, 44, 45, 48, 77) and n ("the order n = k − λ", p. 45). | §3, §8, §9 | In difference set theory the order is n. | "v ≤ 36", "groups of order v"; "order" only for n and for groups and elements. | SHOULD |
| Cv30 | "Autocorrelation n[g = 0] + μ" with an Iverson bracket, about 50 times, beside the basis notation [x], [0], [g] of the group ring. | §2.1 on | Two meanings of square brackets on one line; the field writes the group ring identity aa^(−1) = n + μH. The additive group with basis [x] is unusual too (Gordon 2023 writes the group ring multiplicatively and switches to additive notation in examples), but defensible for Z_m × Z_n. | Write aa^(−1) = n + μH in statements; keep "autocorrelation" as a word. | SHOULD |
| Cv31 | Colloquial or coined working words in statements and discussion: "a case dies" (11 times), "the box" (24), "bite", "survives / fails / the repair", "the price", "the cost of nonnegativity", "Ma at its edge", "says nothing", "reads D on G itself". | whole | "Is excluded", "the interval [−c, c]", "holds / does not hold". Coined names are fine for a few central objects (slice, channel, transfer), each defined; not for every step. | Replace the working words; keep at most five coined terms and define them (En9). | SHOULD |
| Cv32 | "Tan's channels" in the Introduction and §2.4 before "channel" is defined in §7.2; if the word is this paper's, the phrase attributes it to Tan. "Line tomography", "join", "owner", "spike", "the fold", "twin", "family" (of methods), "the sieve" are also this paper's. | pp. 2, 5 | Attribute the theorem to its author and the name to yourself: "twisted contractions, which we call channels". | Reword at first use. | SHOULD |
| Cv33 | Project identifiers in print: row numbers inside Lean names (`Answer.N170`, `SetRows.N31752`, `O33.hasSDS`); "experiments E20 and E21", "E23 to E25", "experiment E24"; the labels E and N; file names and paths (`cases.tsv`, `instances.csv`, `keycheck.py`, `papers/P2/data/open/searches.tsv`, `BoxRows/Part01.lean`, `objects/`), which also show the internal paper number "P2"; tag names. No criterion ID (C42 …) leaks. | §6, §8–§10, App. | A paper cites an archive by DOI and describes what is in it; it does not print a working tree. | File names only in the availability statement and §10; Lean names only in the index; experiments by description. | SHOULD |
| Cv34 | The table has five names: "Gordon's table", "the repository" (27 times), "the database" (pp. 7, 18), "the table of cases", "our records". "(SDS)" is introduced on p. 2 and never used in prose. "A set" stands for "a signed difference set" ("has a set", 19 times). | whole | One name per thing. | "Gordon's table" for the content, "the repository [36]" for the source; drop "(SDS)" or use it; say once that "a set" means a signed difference set. | SHOULD |
| Cv35 | Headings say that a theorem about difference sets fails: "Example 6.14 (the First Multiplier Theorem fails)", "6.16 (the multiplier conjecture fails)", "6.17 (Johnsen's conditions fail)", the run-in head "What fails". §2.4 has it right ("are false for signed difference sets"). | §6.2, pp. 23–24 | The theorems stand; their analogues for signed difference sets are false. A specialist reads "the multiplier conjecture fails" as a claim about difference sets. | "The analogue of the First Multiplier Theorem does not hold"; for the conjecture: "its analogue for signed difference sets is false". | SHOULD |
| Cv36 | "He and Wu [47] settled 45,364" in the Introduction, without the note that §9.1 has ("the count is ours"); `frame.md` records that He and Wu's own count differs by 3. | p. 2 | A number attributed to a paper must be that paper's, or the difference is explained where the number first appears. | The explanation at the first mention (a footnote), or their number with ours beside it. | SHOULD |

### Section lengths

| # | Finding | Why | Fix | Rank |
|---|---|---|---|---|
| Cv37 | §1 1 p.; §2 3.5; §3 1.5; §4 8.5; §5 3.5; §6 8; §7 4; §8 8.5; §9 10; §10 3; §11 1. App. A 3, B 15, C 6, D 5. | The application section is the longest; the Introduction the shortest; three theory sections exceed 8 pp. | §1 to about 4 pp.; §9 to about 5 (St8); §8 to about 5 (St6); §6 split (St5); §4 loses nothing but its count sentences and Lean notes. | SHOULD |

## 7. What reads as "written by outsiders" or "machine-generated", and what risks rejection

| # | Finding | Where | Why | Fix | Rank |
|---|---|---|---|---|---|
| Vo1 | Draft scaffolding in the PDF: two TODOs; the holding subsection on p. 39; the stale organization paragraph; "This is not in Lean" for the fold (p. 4) against its Lean name on p. 49; 14 pointers to the wrong section. Pending (C11, B2). | — | A referee takes these as the state of the whole. | Before the PDF leaves the repository. | MUST |
| Vo2 | A ledger tone. Every result ends with its credit, its count and its priority; there is a subsection "Who was first", a table with the dates on which sources became public, a footnote with the dates of repository pushes, and literature searches with their dates ("searched 30 November 2026"). | §3–§9 | A paper states results; a lab notebook states when and by whom. To a reader in the field this is the strongest sign of an outsider. | Cv8, Cv14, Cv25; dates of searches and pushes out. | SHOULD |
| Vo3 | One template for every result: lead-in, statement, proof, "For difference sets this is X; the signed form is ours", "It settles N cases", "Example. There is no signed difference set with parameters …". More than 30 instances; the openings of §3–§7 share their last two sentences and the endings their first. | §3–§7 | Uniform shapes are what readers now take for generated text. | Vary by content: some results need an example, few need a count, none needs "is ours". | SHOULD |
| Vo4 | Hedged novelty: "we found no earlier statement", "we found it nowhere in print", "we know no public record before ours" (about 15 times; "in print" 12 times). | §3–§9 | "To our knowledge this is new", once per main result, in the Introduction. | Delete the rest. | SHOULD |
| Vo5 | Statements of what was not done: "which we have not compiled" (3 times), "we did not compare the sets", "we have not tested whether it is the set of this construction", "We have not built these certificates", "We have no log of one build", "whether they exclude any of them we have not tested", "not yet part of the library". | §8–§11 | A referee reads each as unfinished work. Honest, but the place for it is a limitations paragraph, and most items are a day's work. | Do it, or say it once in §10 ("Limitations"). | SHOULD |
| Vo6 | The paper talks about its own rules: "By the rule of this paper", "We call a method a construction only where Lean proves it as a general theorem", "Each numbered statement is printed in the form Lean proves", "We count none of them as ours". | §2, §8, §9 | Conventions are stated once, in the Introduction. | One "Conventions" paragraph. | SHOULD |
| Vo7 | Sentence shapes: chains of short declaratives without connectives ("No positivity enters." "The proposition is ours." "Only this reading is ours."); the colon as the main connective (about 300 in the main text) and the semicolon (about 420, eight a page). | whole | Reads as notes, not as exposition. | In the family sections, join the credit sentences into one paragraph of history per subsection. | TASTE |
| Vo8 | Sources by AI systems cited as authors ("Claude (Anthropic)", "GPT-6 (OpenAI)"), "produced by AI systems, as the deposit states", and no AI-use statement of the paper's own yet. | refs, §9.3 | Journals differ on citing such sources; all want the paper's own declaration. EJC: papers "mostly written by AI without thorough checking by humans will not be accepted". | The declaration is St9. Cite the notes by title and server in the text (Cv9); check the venue's policy before submission. | SHOULD |

Grounds on which a referee could reject or ask for a major revision on presentation alone, in order: the length and the
three jobs (St1); the Introduction (St2, En1); known theorems reshaped and written proofs demoted to remarks (En2, En3);
counterexamples not shown (En5); sources not read and no AI declaration (Cv7, St9); the draft state (Vo1); priority
accounting against non-archival sources in the body (Cv8); "open" redefined (Cv15); §9.5 (Mt6).

## Decisions of `frame.md` that go against convention

| Decision in `frame.md` | Convention | Finding |
|---|---|---|
| "Every numbered statement says exactly what Lean proves; general forms not in Lean are remarks marked 'proved on paper' or 'proved in [source]'." | Results in their published form; a written proof makes a proposition; the formalized form as a corollary or in the index. | En2, En3, En4 |
| "New results … marked as ours"; "Credit on every statement". | Novelty is claimed once in the Introduction and shown by the environment; credit once per result, after the statement. | Cv25, En7 |
| The carry-over principle ends §2. | An overview with forward references belongs to the Introduction. | St4 |
| "The one-line count sentences after the theorems stay." | Counts once, in a table. | Cv14 |
| §6 "Field descent and multipliers" as one section with three subsections. | The main negative result should be visible in the table of contents. | St5 |
| The introduction's verification paragraph: "every numbered statement and settled case is a Lean theorem". | True only with the † exceptions; say which. | En2, En11 |
| The project's trust rule (nothing counts until Lean checks it), used in the paper as the meaning of "open"; this one is the paper's wording, not a line of `frame.md`. | Open means no proof or construction known. | Cv15 |

Decisions that agree with convention and should stay: known results as "Result" with the source; each failure next
to the theorem it limits; the two lists (new results, failures) in the Introduction; no separate discussion section;
per-case data outside the paper; the family table replacing the table of known results.

## Proposed table of contents after the fixes

| § | Title | Content, with the present location |
|---|---|---|
| — | Title, abstract (150–200 words), MSC, keywords | — |
| 1 | Introduction (about 4 pp.) | 1.1 Signed difference sets and Gordon's table. 1.2 Main results: Theorems A–D, the family table, the counterexamples. 1.3 Method: what carries over from difference sets (§2.4, Table 1). 1.4 Formal verification and conventions (the † marker, the kinds of computed claim). 1.5 Related and concurrent work (§9.3 in one paragraph). 1.6 Organization |
| 2 | Preliminaries (about 4 pp.) | 2.1 Group rings and characters. 2.2 Basic identities and contractions. 2.3 Difference sets, weighing matrices, partial difference sets. 2.4 Multipliers and McFarland's theorem (Results 6.7, 6.9). 2.5 The elements G ∓ D (identity (1) as a lemma). Terminology table |
| 3 | Counting conditions | 3.1 Support parity. 3.2 Complement bounds. 3.3 One zero (Result 9.1) |
| 4 | Self-conjugacy and character values | 4.1 Turyn's congruence. 4.2 Ma's lemma, with Theorem B.12 and Theorem 9.4 (CW(195,100)). 4.3 Characters of p-group quotients |
| 5 | Primes dividing n exactly once | 5.1 Vanishing modulo p and Wilbrink's theorem. 5.2 The slice congruences and their consequences |
| 6 | Field descent | §6.1 |
| 7 | Multiplier theorems | 7.1 Results that carry over. 7.2 Counterexamples to the First and Second Multiplier Theorems (sets printed). 7.3 The multiplier −1. 7.4 Multiplier theorems via G − D. 7.5 Orbit counting |
| 8 | Combining several quotients | 8.1 Line sums on Z_p² (with the Z7 × Z49 proposition, if kept). 8.2 Twisted contractions and Tan's multiplier theorem |
| 9 | Constructions | 9.1 Transfer. 9.2 Partial and relative difference sets. 9.3 Doubling. 9.4 A skew Hadamard difference set minus a partial difference set |
| 10 | Application to Gordon's table (about 5 pp.) | 10.1 The table and conventions. 10.2 Results by family (Table 6, Figure 7). 10.3 The new sets (Table 3). 10.4 Corrections and comparison with version 2.0. 10.5 The open cases (types, smallest cases, the example) |
| 11 | The Lean formalization | 11.1 The formal statement and the trusted base. 11.2 How a case is certified. 11.3 Size, and errors detected by the check. 11.4 Matching statements to table entries. 11.5 Limitations |
| 12 | Open problems | Five mathematical questions (now 1, 2, 3, 7, 8) |
| — | Acknowledgements. Use of AI tools. Code and data availability | unnumbered |
| A | Further criteria | now B; A.1–A.5 by family |
| B | Computer searches | now C.1 with §9.4's searches |
| C | Tables | C.1 the criteria by family (now D). C.2 parameters of the new sets (now C.2). C.3 sources for the new sets (Table 4). C.4 other public sources (Table 8) |
| D | Index of Lean names | now A |
| — | References | last |

Splitting §6 into 6 and 7 (St5) is the one change of numbering against `frame.md`; without it the sections stay 1–11.

## Top 10 changes, in order of impact

1. **Write the Introduction as the paper's case** (St2, En1, Cv2): the mathematical theorems, the failure of the
   multiplier theorems, the family table, related work; census counts as prose and table, not "Theorem 1.1"; the
   abstract after it.
2. **Decide length and scope** (St1, Mt1–Mt6, St8, St6): main text to 40–45 pp. by moving the ledger material (Tables 4 and
   8, priority, searches on open cases, §9.5) to appendices or a supplement, or split into a theory paper and a table
   paper.
3. **Undo the Lean-first shape of the statements** (En2, En3, En4, Cv12, Ap4): Results in their published form with the
   formalized form as a corollary; conclusions stated as conclusions; "proved on paper" remarks become propositions
   with proofs and a † convention; Lean names only in the index.
4. **Make the paper vouch for itself** (Cv7, St9, Vo1, Cv3, Cv10): read or remove the sources described as not opened; write
   the AI-use declaration, acknowledgements and availability statement; clear the TODOs, the holding block and the
   bibliography notes.
5. **Show the counterexamples and fix the clashing term** (En5, Cv28): the sets on which Hall's theorems fail printed in
   the paper, stated as propositions; "numerical multiplier" renamed.
6. **Take the provenance ledger out of the mathematics** (Cv8, Cv14, Cv25, Vo2, Vo4): one related-work paragraph and one
   appendix table; no "is ours", "it settles N cases", "posted first", dated searches.
7. **Repair the order of dependence** (St3, Mt10, St7): multipliers and McFarland's theorem into §2; Theorem B.12 into
   §4; the CW(195,100) theorem and the Z7 × Z49 result into the theory sections.
8. **Rebuild §9 around the reader of the table** (St8, Cv15, Mt3–Mt6, St12): five pages; the 3,098 as "not verified here",
   split into decided elsewhere, claimed elsewhere and open in every source (934); open problems as mathematics.
9. **Reorder the appendices and move them before the references** (Ap1–Ap5, St10): further criteria, searches, tables,
   Lean index last.
10. **One heading scheme and plain terms** (Hd1–Hd6, En7, En8, Cv29–Cv35): numbered subsections, one run-in level, no "The
    reach of …" subsections, noun-phrase headings, short theorem names without "rule P", no "dies", one name for the
    table, no file names or row numbers in the text.

## Counts per rank

| Rank | Findings | IDs |
|---|---|---|
| MUST | 15 | St1, St2, St3, St7, St9, St11, Mt10, En1, En2, En3, En5, Cv3, Cv7, Cv28, Vo1 (St2, St11, Cv3, Vo1 are pending in the roadmap) |
| SHOULD | 67 | — |
| TASTE | 20 | — |
| no change | 6 | Hd9, Mt9, Mt12, Cv6, Cv16, Cv24 |

