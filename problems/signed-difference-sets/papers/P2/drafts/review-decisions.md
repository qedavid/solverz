# Structure review: the user's decisions (2026-12-01)

Findings: drafts/structure-review.md. Applied in one fix pass before polishing (the user: 'we fix the paper before we continue').

- St1 (scope/length), decided after the comparables survey (drafts/comparables.md): ONE research paper, not a survey, in the shape of Leung-Schmidt 2016 (JCTA, 45 pp) and Nelson-Swartz 2025 (44 pp): about 45-60 journal pages, i.e. about 20,000-30,000 words (roughly half of today's ~60,000; P2's layout holds ~700 words/page vs EJC ~400). The classical transfer told compactly (Results quoted as published, 'the proof carries over' in a sentence; full proofs only where the signed case differs or fails); the new results in full; the application to Gordon's table short (a few pages, two or three tables); verification about 2-3 pp; per-case data and the priority ledger in the archive. Venue: EJC (no page limit) first. Also settles St4: the transfer overview moves to the introduction ('Method: what carries over').
- St2, En1 (introduction): not a decision now; the introduction and abstract are planned together at C11 (theorems not counts, 3-5 pp, related work, organization) and written by a Fable agent.
- St3: new §2.4 'Multipliers' (definition, McFarland's theorem and its quotient form, today's Results 6.7, 6.9); §6.2 opens with what fails.
- St7: Theorem 9.4 (no CW(195,100) = the SDS (195,100,0) on Z195) with its proof to §4 after Result 4.13, §9.5 cites it; §9.5 frames difference sets and weighing matrices as special cases (not 'beyond'); Result 9.1 to §3 or the further-criteria appendix; Remark 9.2 shortened to three sentences; Remark 9.3 (C112, Z7 x Z49) becomes a Proposition† with a full proof in §7 (Lean on the list).
- St9, Cv3: at C11, unnumbered end matter before the references: Acknowledgements; Use of AI tools (what AI did; Lean + refuter process; what the human authors checked; the user's input on the wording); Code and data availability (from §10.7, archive DOI at release); the date.
- St11, Vo1: the holding block goes: Table 5 dropped (the family table in the introduction replaces it), Figure 6 to §9 or the introduction, the heading deleted; the other scaffolding (TODOs, organization paragraph, the fold sentence, 14 wrong pointers) in the fix pass.
- Mt10: Theorem B.12 (block structure at n = p^{2a}) with Remark B.10's identity moves into §4 (general, short proof), before Theorem 7.5 uses it.
- En2: the † convention: one §1 sentence 'All numbered Theorems, Propositions, Lemmas, Corollaries and Results are formalized in Lean, except those marked †'; 'Remark (proved on paper)' and 'This is not in Lean' go: Remark 2.4 -> Lemma (with source), Remark 9.3 -> Proposition† (St7), Remark 5.9 out, Remark 4.20 deleted, B.2/B.4/B.10 likewise, stale ones fixed (the fold has Lean). Paper-only results still do not count as settled (frame.md's rule kept, presented as the field reads it).
- En3: the eight pairs 4.3/4.4, 4.5/4.6, 4.8/4.9, 6.7/6.8, 6.10/6.11, 6.12/6.13, 7.1/7.2, 7.6/7.7: Result = the theorem as published (specialized if needed, saying so; 'the proof carries over to SDS' where true), then 'Corollary (the form we use)' = the formalized statement. Each source's exact statement must be checked against the source.
- En5: Examples 6.14-6.17 become Propositions ('The First Multiplier Theorem fails for SDS: ...'), the sets printed (+/- elements or orbit representatives; long ones in a numbered appendix table), Lean names only in the index.
- Cv7: all 'not opened' sentences and bib notes ('not opened', 'Title to verify', 'As cited in') go; the user fetches Davis-Jedwab 1997, Dillon 1985, ALMNR 2006 (and the optional others from credit-checks-log.md); an agent checks P2's sentences against the texts.
- Cv28: 'numerical multiplier' (D^(t) = ±[g]D) renamed 'multiplier up to sign' throughout (the term means x -> tx in Lander and BJL).
- Source check (drafts/source-check.md): all its corrections and new credits go into the fix pass. FMX 2016 is the first public record for O34 (79,61,38), O35, O36 and (399,313,192), and for the seven FMX sets now marked 'johnson' (the user): census.py's first-public data, solutions.md notes and credits.tsv follow; our Lean checks stay ours.
- Density/style (the user): the EJC LaTeX template; a writing guide of field best practice, not rigid rules or house flavour: the writers imitate model papers (Leung-Schmidt 2016 JCTA, Gordon 2023 DCC, Tan 2018, Nelson-Swartz 2025): key equations displayed, sentences that carry one point, proofs in readable steps, credit once at the statement, no Lean names or counts in the running text. No numeric limits like paragraph lengths.
- SHOULDs (the user): accepted as one batch, as instructions for the fix pass, every SHOULD that follows from the decisions above (St6, St8, St12, Mt1-Mt14, Ap1-Ap7, En4, En6-En13, Hd1-Hd6, Hd10, Cv8-Cv14, Cv17, Cv19, Cv22, Cv23, Cv25, Cv27, Cv29, Cv31-Cv37, Vo2-Vo6); the six real choices (St5, St14, St10/Ap5, Cv15, Vo8, Cv30) decided one by one below. Appendix order: A further criteria, B searches, C tables, D Lean index (last).
- St5: §6 splits into §6 'Field descent' (Schmidt's method, inertia, orbit counting) and §7 'Multipliers' (what survives, what fails with the counterexamples printed, the repair); later sections renumber.
- St14 (the field's way): a notation paragraph in §2; few coined terms, each a Definition at first use; no glossary (glossaries are for books and theses).
- St10, Ap5: appendices before the references (the field's order).
- Cv15: the 3,098 are 'not settled here', classed by the strongest public evidence: formal proof elsewhere 91, public computation 94, sketch 3, claimed without evidence 1,976, open in every source 934 (census macros); our search labels a second layer; 'open' means the 934 only. On the list: compile Johnson's 70 Lean proofs, run his 94 replay scripts.
- Vo8: AI-written sources cited by the posting account or platform + title (not the AI as author), one neutral note 'generated with AI tools, as stated by the deposit' where discussed.
- Cv30 (the user, the field's form): statements use the group-ring equation aa^(-1) = n + μH (for an SDS: DD^(-1) = n + λG); 'autocorrelation' stays as a word in prose; a formula on single values uses the Kronecker delta (Σ_x a(x)a(x+g) = n δ_{g,0} + μ); no Iverson brackets; [g] only ever means a group element. About 45 places (technical 18, descent 7, lines 7, characters 3, primeonce 3, counting 2, preliminaries 2, constructions 1).
- TASTE (the user): 16 accepted as one batch, as instructions for the fix pass: St13 (§3 stays a short section), St15 (a paragraph on the conventions of verification in §1, with C11), Hd7 (§9 keeps 'Application to Gordon's table'; its opening sentence rewritten), Mt5 (the worked case keeps the half page on which hypothesis of each tool fails; the run log goes), Mt8 (the two counting paragraphs of the multiplier section: two sentences each, the table stays), Mt15 (one timed build of the whole library on the final night, its time stated), Ap6 (arXiv keeps the Lean index and the long tables; the cover letter says what can be a supplement), En14 (one enumeration style in statements: (a), (b) or (i), (ii)), En16 (equations numbered per section), Cv4 (MSC with 11R18 added; keywords 'circulant weighing matrix', 'multiplier theorem' added), Cv5 (no table of contents in the journal version; PDF title and author set), Cv11 (dates as '12 November 2026' in prose; commit hashes only in the bibliography or the availability statement), Cv18 (captions say what is shown; column definitions move to the text or a table note), Cv20 (table columns for the reader: no 'Lean name' column, 'Gordon' as a table note, 'Ours' renamed 'New here'), Cv26 (standard facts, the two steps of a multiplier proof among them, explained once), Vo7 (covered by the writing guide: connected exposition, one paragraph of history per family). The four choices (Cv1 title, Cv21 Figure 1, En15 names against kinds, Hd8 the Introduction's subsections) one by one below.
- Cv1 (the user): the title is decided with the Introduction and abstract (C11); today's title is a working title. Candidates on record: 'Signed difference sets in abelian groups: nonexistence criteria and constructions, formally verified in Lean' (14 words); the reviewer's '... nonexistence criteria, constructions and a formally verified census' (pulls against §9 as an application); 'Nonexistence and constructions of signed difference sets in abelian groups'.
- Cv21 (the user): Figure 1 (the contraction on a (6,4,0) set) is dropped from the paper; its source stays in the repository (README, talks). Figures that stay are checked in grey.
- En15 (the user): 'Theorem 5.3 (slice congruences)': a Theorem with a descriptive tag (a tag is optional and ours to choose; authors do not name results after themselves); the prose says 'the slice congruences' or the number, 'slice lemma' leaves the paper, Lean names stay. Its credit line says what is ours (the statement) and that rule P was public earlier. 'Proposition 4.2 (box bound)' becomes a Lemma; the two unnamed Theorems of the constructions section get descriptive tags.
- Hd8 (the user): the Introduction's headings are decided when it is planned (C11). Starting proposal on record: 1.1 Signed difference sets and Gordon's table; 1.2 Main results; 1.3 Method; 1.4 Formal verification; 1.5 Related work and organization; or no headings if it ends near two pages.
- All 108 findings of the structure review are now decided (15 MUST, 67 SHOULD, 20 TASTE; the rest are notes). Next: the plan of the fix pass.

## Decisions after the rewrite (the user, 2026-12-02 evening)

- Length: about 100 pages, a core of about 60 and appendices of about 40, everything in one paper (no supplement, no second version). Trimming goes on where text is not necessary; substance stays.
- The cyclotomic version of the slice congruences (old Remark 5.9): one sentence back in Section 5 after the proof of Theorem `thm:slice` (the same proof gives the congruences for coefficients in Z[ζ_h], modulo every prime above p); no claim on Butson matrices; no Lean work for this paper.
- The three small paper-only claims (side notes to `thm:smallexp`; the general form of `thm:planar`; 'the plus set is also a partial difference set' at `thm:pdsconverse`): on the Lean list as one batch, low priority, behind the statements with a dagger; the paper stays as it is until then.
- Johnson's Theorem A: a short remark in Section 7 now (after Remark `rem:ramified`; what the theorem says, that we have not verified it, that with it four more cases would be excluded; the ready text is in `drafts/fix/s07-report.md`, part 5, point 10), and its key lemma and the four cases on the Lean list with HIGH priority (the user: settle the four cases properly); when Lean has them the remark becomes a theorem credited to Johnson and the cases are proposed as Solutions.
- Credits to preprints and repositories: where another written source states the same result or a special case as a theorem, the statement's credit line says so in one neutral clause (Gokanakonda at `thm:rdscomb`(a), at `rem:nl` and at Turyn's congruence for H = G, j = 1; 4ndrxxs at `thm:slice` (case i = j), `cor:ruleP` (their bound p < |V|) and `thm:ruleR`; the ProofXiv notes at `thm:parity` and where the reports list them; Masselot where a statement, not a case, is concerned). No dates, no 'first', no 'independently': that narrative is for the Introduction's related-work paragraph and the sources table. The reports' part 3 list every such credit.
- The signed-Lehmer classification (C114): a Proposition with a dagger in Section 9.4 (the conditions on the prime, the parameters, the proof as the finite case analysis on the cyclotomic numbers of order 8 with its references; R126's wording), replacing the three sentences of text.

## Decisions on the audit list (the user, 2026-12-03 afternoon; list: `drafts/audit/README.md`)

Order: these decisions, then the clean pass (the main session), then sources, baseline, Introduction, trim, polish
with the user's read, refuter, release.

1. Problem `prob:oneminus` stays, with the true counts (97 not settled here, 25 open in every source).
2. The paragraph "How to attack a case" is restored at the end of 10.2, marked as a heuristic (about 120 words).
3. Unformalized results in running text: the three cheap ones are formalized (p | lambda for a cyclic Sylow
   subgroup after `prop:maedge`; the rule on pairs of quotients in 10.5; McFarland's general form in 7), carrying
   "(not formalized)" until done; the cyclotomic sentence (5) and the Bose family sentence (9) get "(not
   formalized)" with their source for good; plus one sentence in 11.1 that only numbered statements are covered.
4. `thm:lineblocks`: the formalized form is printed (with the two hypotheses Lean uses), the dagger goes; one
   sentence says the general form follows the same argument.
5. Example `ex:doubling`: its two pieces are printed.
6. Problem `prob:lander` asks R94's question ("Does every signed difference set with lambda > 0 in Z_2 x V, |V| odd,
   n even and prime to |V|, have fibres of even weight?"), with one sentence that a yes empties both families.
7. Corollary `thm:descent` in McFarland's standard form; the small Lean lemma it needs goes on the Lean list.
8. Count columns of `tab:overlap` (10.2) and `tab:reach` (C.1): the same plain names, defined once: "Cases settled",
   "Excluded by its test(s)", "Excluded by no other"; "Credited" leaves the criteria table (the family table's
   "Cases settled" is the section-order credit). The user: the old names were draft names, the field's way is plain.
9. Appendix B.2: one reference per search method (Kirkpatrick, Gelatt, Vecchi 1983; Elser, Rankenburg, Thibault
   2007; Huangfu, Hall 2018), fetched and read first.
10. Item 5: ALL unread sources are fetched (the 17, the about 25 credit-only ones, the 3 method references); the
    user fetches into `scratch/lit-p2/`.
11. The trim comes after the Introduction and before the refuter check.
12. The user has read the paper ("good for now"); after the Introduction and the trim, a polish and the user's read of
    the whole paper.
13. Lean work restarts now (the RigidRows parts, the Lean work decided today), during the day.
14. E26 is closed as stopped (N839, N851 under Q2 left); the table note marks the count as a lower bound.
15. The untracked generated files: the main session sorts them in the clean pass (commit what a counted case, an
    experiment or the root needs; list the rest per folder; delete only after the user has seen the list).
16. Johnson's 70 Lean proofs are compiled and statement-checked before the new baseline (like 4ndrxxs'); the 94
    replay scripts after that, only if cheap.
17. The main folder's uncommitted setup of circulant-weighing-matrices: the main session looks at it and reports.
18. The conversation before 2026-11-29 is not audited; the decision files are trusted.
19. Release: Johnson is contacted after the preprint, with the others (Gordon, Masselot, Gokanakonda, 4ndrxxs); the
    draft goes into the release notes. arXiv: planned now (does the user's account post in math.CO; endorser
    candidates, Gordon first; a literature sweep the day before posting; a target date after the Introduction);
    the endorser is decided at release. The cross-table follow-ups (Lean certificates, a short note) go on the list
    "Outside P2". The per-case time limit of experiments stays a P2 decision (no project rule).

## Decisions of 2026-12-03 evening (the user, after the background work)

- N31416 (C116): a Solution after a short refuter check of its Lean statement and of C116 against Remark
  `rem:johnsonA`; then into `solutions.md` with the new baseline.
- Johnson's 15 cases that do not compile on v4.36: download his toolchain (v4.33.0-rc1) and the prebuilt Mathlib for
  his revision (`lake exe cache get`) into a separate folder; fallback a night build if the cache is missing.
- The untracked files: commit the files the inventory marks COMMIT (the TomographyLatRows only after regenerating:
  on the later list); keep the leftovers untracked for now (nothing deleted).
- RULE (the user): long-running Lean and compute work goes on a list for the coming weeks ("Later, after the paper
  is with Gordon", `drafts/open-items.md`); the paper says "not formalized" where it applies, and the results are
  filled in as they come. Tokens now go to finishing the paper and the refuter runs. On that list now: the pruning
  orbit search for Theorem A's three cases (N9542, N33768, N33766); the Klein3Rows generator fault (Parts 11 to 14);
  the E38 line-tomography rows (regenerate, build); C112 (Z7 x Z49); C115; the C113 step 2 cases; the cyclotomic
  slice congruences; the Bose family; McFarland's M' theorem; the MFGRows modules that do not fit this PC.
- The main folder's setup of circulant-weighing-matrices: committed on main.


## Decisions of 2026-12-04 evening

- Round 1 of the clean pass (`P2-round1-changed-pages.pdf`): the user read it, "looks good".
- The 27 sources: the user fetches them later; the comparison (plan step 2) waits.
- Solutions: the about 22 cases newly checked in Lean are listed with the baseline (`drafts/baseline-candidates.md`)
  and approved by the user before the tag; the baseline and the v1.0 data package draft are prepared by an agent
  (running since 2026-12-04 18:05), nothing published.
- The Lander goal `LanderLms.Goal`: a refuter audits it before approval, when the Lander work resumes.
- Open problem 2 gets one sentence on the Lander partial results, marked not formalized (done, 4ba31b4b).
- Section 4's three skippable blocks: decided at the trim.
- The two model papers (Leung-Schmidt 2016, Nelson-Swartz 2025): used at the polish; added to the user's fetch list.
- Audit row 2.3: one sentence in Section 9 on the partial-difference-set construction's reach (2 with a set, 43
  impossible, 13 unknown), numbers as macros from the data; given to the round-2 fix agent.
- Check 2 (`thm:epattern` vs Lean): close the gap in Lean (a certificate-free corollary and the explicit alpha);
  check 1 (`rem:ramified`): formalized, gets its own index row.
- Round 2, question 1: the PDS sentence (row 2.3) waits for the source step (plan step 12): the verdicts become a
  committed data file read by a generator, each of the 43 cited from a source we read.
- Round 2, question 2: row 2.1 (five clauses on what does not work): an agent re-derives the three counts as
  recorded experiments, then writes all five clauses.
- Round 2, question 3: McFarland's thesis is cited "Thm. 6, as quoted in Gordon-Schmidt" (multipliers.tex).
- Round 2, question 4: Panasenko-Shalaginov's journal version goes on the user's fetch list; arXiv until then.
- Round 2, question 5: keep overview.py's reading of E27/E28 (the "14 runs" from data) and the agent's five
  judgment calls (s >= 0; the period d; 10.5's computation named; the date form; the table note's method names).
- The baseline's candidate Solutions (2026-12-04 evening): the user approves 23 of the 24 in
  `drafts/baseline-candidates.md` (14 by C90, 7 by C55, 2 by C54); N36257 (C41) after a short refuter check of
  its row, then to the user again. The tag waits only for the 23.
- Row 1.21 (the line-by-line read of Appendices B and C) is folded into the audit's O4 (wave 2), which reads them
  with the four checks; the findings go through with the user.
- Row 2.1 (the agent's report, `drafts/row21-log.md`): clauses (1) (plain contraction, limited to v < 384: kept),
  (3) (field descent at p = 2 needs 8 | d) and (5) (p^b <= 2c is attained) written; (2) was false (E40 excludes 4
  open cases on Z9 x Z3: N8521, N23592, N33274, N33715, by computation only) and (4) out of date: both dropped.
  The 4 cases go on the later list (Lean rows and a refuter, then Solutions in a later version).

## Decisions on the audit's wave 1 (2026-12-04 night)

- The clear fixes of R138, R139, R141, R142 and R140 are applied by one agent, checked by the researcher; the
  changed pages go to the user.
- The four statements printed more generally than Lean (Thm 7.10's strong form, three Section 4 results with a
  certificate hypothesis, Cor 7.2's parity clause, Thm 8.9's primitive-root data): closed in Lean (an agent).
- N29069 and Proposition 3.6(b) (R140 U1): a refuter checks the argument with Arasu-Jungnickel-Ma-Pott first (R144);
  if it survives, part (b), an AJMP Result with a dagger, and N29069 to "settled by published work".
- Arasu-Xiang 1995 credited "as quoted in Arasu-Seberry, Thm. 12" (on the fetch list); Proposition 9.10 stays,
  with a sentence that its only instance is (243,121,40) by AJMP Thm 1.1.
- R144 SURVIVES: Proposition 3.6 gets v >= 2, part (b) (n = 3 mod 4 gives a skew set, lambda = -1) and the AJMP
  classification as a Result with a dagger (given to the fix agent). N29069: a small Lean row after the usage reset
  (the step m | v), then to the user as a Solution credited to Johnson (v1.0, 2026-11-25) as first public record.
- Johnson credits applied (2026-12-05 night, `drafts/johnson-credits-log.md`). Open for the user: (1) the 15 order-135
  rows (N4089 to N4242) are still counted 'claimed without public evidence' though Johnson's preprint P1 now gives
  written proofs (a census change); (2) the credits table's 'new here' column for hcg-blocks and hcg-paley ('the
  sets') while first_public.tsv lists Johnson's dataset first; (3) whether citations should name his checker
  functions (e.g. 'function square_pulse') or cite the dataset plainly.

## The user's eight points on Sections 9 to 11 (2026-12-05 early morning)

1. The table: one full mention ("the table of signed difference sets that Gordon maintains [link]"), then "Gordon's table".
2. Section 10: one credited reason per case and counts per family stay (as experts do); the overlap statistics and the
   "settled by its tests" columns move to Appendix C as supplementary data; no account of how the work went.
3. "How to attack a case" is removed (reverses the decision of 2026-12-03).
4. Gordon's version 2.0 becomes the reference for all counts; one sentence names the earlier snapshot the work started
   from. The census scripts switch reference, then a new baseline.
5. "What is really open": no change.
6. Section 10's compact style is smoothed at the polish (after the v2.0 numbers).
7. Limitations to remove before Monday: Hollon-Rangaswamy-Setlur (small Lean) and the Klein3Rows 11-14 generator
   (11 cases, then to the user). The rest stay listed.
8. C.5 merges into Section 10.6 at the trim.

## The morning agenda, items 2 and 3 (2026-12-05 afternoon)

- 2a: Theorem 4.22 (Sylow divisibility) replaces Corollary 5.7 among the Introduction's main new results.
- 2b: Theorem 1.1 becomes prose (no theorem environment); the index row that refers to `thm:main` is adjusted.
- 2c: the use-of-AI statement takes the audit's wording (R148 O3): the mathematics, searches, Lean and text produced
  with AI assistance; every settled case and every numbered statement without a dagger checked by Lean; daggered
  statements and computed claims not; AI reviews; the author takes responsibility.
- 2d: the acknowledgement thanks Gordon for the table and its data "and for helpful correspondence", without quoting
  the email.
- 2e: "found by searches that the theory guides" becomes "the sets come from searches and constructions".
- 3a: the ten Feng-Momihara-Xiang 2016 sets move to "decided by published work", like the 17 corrections (our sets
  482 -> 472 at the next baseline).
- 3b: the 15 order-135 cases with a written proof in Johnson's preprint P1 get the census class "written proof, not
  checked by us" (still not settled here). The census records the kind of public evidence, not its correctness.
- Open: 3c (the credits table's "new here" for hcg-blocks, hcg-paley; citing Johnson's checker functions by name).
- From the data release (the user, 2026-12-05: "take the fixes"), on top of the above: (1) the first-public-record
  rule of `papers/P2/zenodo/ours.py` / `our-records.tsv` (ours = the first push whose state names the answer by the
  case table or any Lean theorem stating it; the same rule as for other sources) also for P2's census; (2) the
  credits per method of `papers/P2/zenodo/methods.tsv` for P2's statements and credits table; (3) sources cited by
  author and year, first public records by author and DOI, no function names (settles 3c); (4) the use of AI in the
  user's own wording of the release README (replaces 2c).
- 4: Proposition 'levels' stays as Lean has it; a remark (not formalized) says the condition always holds for
  gcd(n, w) = 1 by Leung-Schmidt Theorem A (R150).
- 7: open problem 3 gets one sentence: no counterexample in all stored sets and small groups; open in groups with two
  cyclic factors of order p^2 or more (the sketch stays unreviewed, no theorem claimed).
- 8a: N37218, N37219 approved as one Solution (Johnson's dataset v1.0 first public record). 8b: the other ten
  Klein3Rows cases go on the later list (a cheaper certificate, after Gordon).
- Voice: the mathematical "we" throughout, also for a single author; the use-of-AI paragraph says "under the author's
  direction" (the user, 2026-12-05).
- The end matter's AI paragraph becomes "About this work", in the user's first person (his own words, 2026-12-05):
  not a mathematician; the mathematics produced by AI under his direction; Lean checks every settled case; AI reviewers
  checked each result and its credits before he approved it; what Lean does not check (that statements say what the
  paper says; definitions printed in Section 11; the key check); daggers and computed claims not formalized.
- The AI paragraph, final (the user, 2026-12-05): "Use of AI", the user's Zenodo wording adapted to the paper (adds
  constructions, "this text", and that daggered statements and computed claims are not formalized); replaces the
  "About this work" version.
- Voice, final: the body and proofs say "we"; the end matter (use of AI, acknowledgement) is in the author's "I".
- C.5 into Section 10.6 (the user, 2026-12-05 evening; sharpens decision 8): at the trim, 10.6 takes C.5's table of
  open entries of Gordon's other tables (weighing matrices, circulant weighing matrices, difference sets) and its
  explanation, and is retitled "Gordon's other tables"; C.5 goes. The text keeps saying that these exclusions are
  computed (criterion formalized, hypotheses checked per entry by two independent programs), not Lean-checked per entry.
- Section 10's frame (the user, 2026-12-05 evening): (A) a new 10.4 "The state of the table" replaces today's 10.4: one
  table of tiers (settled here / decided elsewhere: 21 published, 231 Johnson's sets / others' evidence for the cases
  not settled here, by kind / open in every source), our exhaustive searches as one line, the list of published
  decisions as its evidence; 10.5 keeps only the mathematics of the remaining cases. (B) Table tab:state stays,
  minimal. (C) Version 1.2 stays only as history: Figure 1's caption as the flow (v1.2 open -> He and Wu -> version 2.0
  -> this paper -> others -> open everywhere) and one paragraph in 10.1 (He and Wu's share; our corrections of
  9 November taken into version 2.0; the 105 cases version 2.0 decides that we settle too, 60 of them public in our
  repository first); the long comparison paragraph goes; the corrections are stated against version 2.0.
- Fix agenda of 2026-12-06 (R152 to R155), the user's decisions in the evening:
  (1) Two terms, used the same way everywhere: *settled here* = our own answer (our set or our proof of
  nonexistence) as a Lean theorem, credited to whoever was public first; *verified here* = another source's set or
  published result checked in Lean, credited to that source. 19,012 settled, 252 verified, 3,061 neither ("not settled
  here" means only these). 10.1: "we settle 105 of them as well and verify 23 more".
  (2) First records said plainly: 10.3 becomes "The signed difference sets of this paper", with one sentence on who was
  public first for the 457 sets; one sentence after Table 5 for the 19,012 cases; "new" goes from Table 4's caption and
  Appendix C's headings.
  (3) Availability: everything behind the paper in the repository at the paper's final tag (pushed with the user's go
  at sending); Zenodo named for the Lean library and the sets, no remark on version 1.0. The user publishes a v1.1 from
  the final baseline when the paper is sent (its version DOI can be reserved on Zenodo in advance).
  (4) Johnson's dataset counted in version 1.2 (4 December) in the final baseline: 89 more claims of no set, 933 open
  becomes 924 if nothing else moves.
  (5) Use of AI, four small changes (applied): the models named (Claude Opus and Claude Fable), "the new nonexistence
  criteria", "separate AI agents", "I am responsible for the content of this paper." The release README's matching
  paragraph is the other session's (keep the two in step at v1.1).
  (6) The cuts, one by one (the user, 2026-12-06 evening): Appendix D (Lean index) stays for good. C.2 (parameters of
  the sets) to the data release in the next version. C.3 (sources for the sets) stays (credits belong in the paper).
  R155 L1 (13 small Appendix A statements to a supplementary note): no, results a count rests on stay in the paper.
  Proposition 8.5 (Z7 x Z49, dagger): stays as it is; it proves the n = 196 cases and a weighing matrix entry, only
  unformalized; formalize it later (later list). L2 (Table 4, 18 rows): stays. L3 (Section 7.4 reordered, Johnson's
  Theorem 7.13 first): tonight. L4 (Example 4.20, Figure 3): stays. L5 (nonnegativity principle once) and L6 (11.3's
  generator faults to two sentences, 11.5's sentence dropped): tonight.
  (7) (4606,3070,2046): tonight the text states the two targets (sum 3070, sum of squares 29,668) and the bound
  argument (coefficients in [0,14]) instead of the 4,240-candidate search; the Lean theorem goes on the later list.
  (8) C.5 into Section 10.6 "Gordon's other tables": tonight. (9) The 13 "found independently" credit lines become
  "also in [x]"; Section 1.1 says once that our results were obtained independently.
- Send plan, decisions of 2026-12-13 (the user): (1) Section 7.4 as the fixer left it (Johnson's Theorem 7.13 first,
  7.10 and 7.12 as its special cases, kept for their Lean names and counts), the lead-in reworded. (2) Problem 3's
  closing clause stays dropped. (3) One final tag `signed-difference-sets/P2-v1`: the state behind the paper, its checks
  and the approved PDF; never moved after sending; the p2-baseline-* tags stay internal. (4) Public as a clean snapshot
  (one commit, no history, no third-party texts) tagged P2-v1 and pushed, as data-v1.0. (5) Zenodo v1.0 is published;
  v1.1 (DOI 10.5281/zenodo.24943140) is built from P2-v1 and published at sending.
- The user's read, 2026-12-13 (whole-paper repetition map in the session; points one by one):
  (R1) Figure 1 from version 2.0: bars = the 22,325 cases open in v2.0 (settled here / verified here / not settled
  here, the open-everywhere count above each bar); v1.2 and He and Wu only in 10.1's history.
  (R2) Conventions, one home: the rules (dagger, Result, E/N, finite checks) in Section 2; the trust statement in
  11.1; 1.4 keeps "each criterion proved once in Lean", a pointer to Sections 2 and 11 and the paragraph on others'
  formal certificates; Appendix D's intro only how to read the table; 10.6 points to Section 2.
  (R3) The state of the table, one home each: numbers and tiers in 10.4 (Table 5); history in 10.1; settled/verified
  defined once in the Introduction; first-public credits in C.4 and Table 16 (with a sets column). The Introduction
  keeps a short overview (headline, Figure 1, one sentence pointing to 10.4); 10.2's closing, the repeated credit
  paragraphs of 10.3/10.4 and C.4's second source list go.
  (R4) The 532 E cases stay computed, not settled; the cheap ones (about 300) get Lean certificates in the next
  version and then count.
  (R5) 10.6: four paragraphs with headings, tables next to their text; content unchanged (no shortening).
  (R6) 11.5 unchanged. Next version: resolve limitations (the 12 unbuilt Lean files, (198,150,50), the cheap E cases,
  Proposition 8.5).
  (R7) Appendix B stays whole; a short opening says what each part is for (B.1 part of the proofs, B.2 how the sets
  were found, B.3 information on the cases not settled here, settles nothing).
  (R8) Figure 1 (overview by group order, Introduction) and Table 5 (detail by kind of evidence, 10.4) both stay; the
  repeated prose around them goes (R3).
  (R9) Printed sets: only those that prove or illustrate something (Section 7's counterexamples, Figure 3, Example
  10.1; Section 9's constructions by their construction); all 457 in the release. C.2 moves to the release in the next
  version.
- Layout (the user, 2026-12-13, after the check of the rendered pages): L-a Figure 1 removed (it says little beyond
  Table 5), with the sentence that mentions it. L-b Table 1 stays inside 1.2, caption above. L-c Figure 3's two
  sub-labels on separate lines. L-d Tables 6 and 7 pinned to 10.4 and 10.5. L-e one pointer each in the text for
  Tables 8 and 11. L-f nothing past the right margin: break points in 10.6's two formulas (no rewording), column
  widths of Tables 13 and 16. L-g one caption style everywhere. Deferred to the very end, when the text is final (page
  breaks move with every edit): tables cut across pages (Tables 4 and 10), the heading of Section 12 at a page bottom.
- Final review (Adrian's five lanes, drafts/final-review/, 2026-12-13), the user's decisions:
  F1 10.5's sentence on the two-primes type: "... but 556 are not settled here, and 306 of them are decided in no
  source we know, the most of any type (Table 7)" (lane 5 W1). F2 Appendix A's opening "Sections 3-8"; Proposition
  8.5's cases point to 10.5 (lane 5 W2, W3). F3 Table 9 loses its Total row (lane 5 O1). F4 CW(195,100) as an
  application: abstract "It also settles CW(195,100), listed as open by Arasu, Gordon and Zhang"; in 1.3 last, as
  "An application", saying it also follows from Arasu's theorem and CW(65,25); Theorem 4.12 and its Lean name stay
  (lane 3 O1, R158 M2). F5 label E split: E = complete search, every reduction published or in Lean (418); E' = one
  reduction only in our reviewed notes (114); 10.4 gives both (lane 3 O2). F6 Table 1's "New" block trimmed to the
  results of 1.3, slice congruences, line sums and the signed Arasu-Ma theorem, signed combinations of relative
  difference sets (lane 3 O3). F7 title "Signed difference sets in abelian groups: classical methods, new criteria and
  constructions, formally verified in Lean" (lane 3 O4). F8 Appendix B: "It extends the method of Gordon [§5] and
  Algorithm 1 of Arasu, Gordon and Zhang [§5]"; "meeting in the middle, on the orbit array of Gordon's searches [§5]"
  (lane 2 O1). F9 4.2: part (a) is Arasu's reduction theorem [Thm. 4]; the splitting is in the proofs of Schmidt-Smith
  Lemma 6.2 and Tan Thm. 4.22 (lane 2 O2).
  F10 Theorem 4.22: "No self-conjugacy is assumed" goes (1.3 bullet, Table 1, 4.3); instead: p divides the order of
  the quotient, where Corollary 4.2 does not apply; for even e the divisibility follows from Turyn's lemma; new are
  ceil(e/2) for odd e and, for p = 2, the exact power of 2 in s (lane 4 M2). F11 Gokanakonda: at Corollary 4.2 "For
  H = G and j = 1 the congruence is Gokanakonda's [Thm. 3.1]"; Table 1's Turyn row "(for H = G, j = 1, in [33])";
  C.4: a source decides a case if it states the answer or proves a theorem whose hypotheses the case satisfies (lane 4
  M3). F12 He and Wu's Theorem 3.2 named on p. 15, p. 37 and in 10.1 (lane 4 M4). F13 two sentences, numbers by
  macros: end of 1.3, the classical criteria and searches settle most cases, the five results exclude N cases no other
  criterion excludes (Table 13); 1.4, Johnson's dataset decides N of our cases, N with Lean proofs, our first records
  earlier for N (lane 4 M1). F14 "Lean vs not": 1.4 "... or, for a criterion with a finite hypothesis, as the soundness
  of its check (Section 2)"; 1.3 Bose's sets "(classical, not formalized)"; 10.6 RDS 469 "(formalized for the cyclic
  group only)" (lane 4 M5 a, c, d). F15 Use of AI adds "The printed proofs have not been checked line by line by a
  professional mathematician; the settled and verified cases do not depend on them, since each is a Lean theorem."; 1.4
  ends "The paper was produced with AI tools under the author's direction (Use of AI)." (lane 4 M7, lane 3).
  The user's judgment calls on the small points (the rest is mechanical, applied as the lanes propose):
  F16 Introduction: the object and its history first, counts and terms after; abstract "we decide 19,012 by our own
  Lean-checked answers ...; for 13,834 of these cases and 51 of the sets no earlier public answer is known to us"
  ("settled here" stays the term in the body) (lane 3 U3). F17 He and Wu named first in 1.1's sources sentence; the
  later sources described as unrefereed, most produced with AI tools: "the datasets of Masselot and Johnson, the
  preprints of Gokanakonda and Johnson, two notes on the ProofXiv platform and a GitHub repository" (lane 3 U5).
  F18 the field's words throughout: twisted contraction (not channel), the line-sum test (not line tomography), "L
  lies over y_L" (not owns), the image under [u] -> -1 (not fold), McFarland's sub-difference set theorem (not
  McFarland's descent), one name for support parity; text only, Lean names unchanged (lane 3 U7). F19 Table 4's
  method names in plain words, each defined in one line in B.2 (lane 3 U7). F20 heading tags: 6.3 "(field descent
  along a chain)", 8.8 "(Tan's theorem on a cyclic quotient)", 6.7 a content tag, 7.12 "(a multiplier theorem with a
  size condition ...)" (lane 3 U8). F21 labels: formalized Remarks 5.4, 7.13 become Propositions, A.9 a Corollary;
  Theorem 7.12 becomes Corollary 7.12; the rule "A Result is a theorem of another source, published or not, quoted
  with its source"; trivial Results (translates and -D; Result 2.2; Kronecker) become sentences, the Lean index row
  pointing there (lane 3 U9). F22 Introduction and abstract state hypotheses through v and the 3-rank ("p^t | v", "the
  Sylow 3-subgroup of G has rank at most 2w+1", "a bound on the 3-rank"); Section 4 keeps its form plus one sentence
  (lane 3 U10). F23 the eight insider rewordings of lane 3 M2. F24 record names (E20, E21, E23, E36, R135, R136) and
  Lean names out of the running text: "(computed, not formalized; Section 11.6)", 11.6 maps them to folders, Lean
  names to Appendix D (lane 3 M3). F25 bibliography in AMS abbreviations (lane 3 M8). F26 AI use named for every source
  as it states (Gokanakonda: ChatGPT; Masselot: OpenAI Codex as an assistant), in C.4 and the bib notes (lane 2 U1).
  F27 Johnson's entry says version 1.2 is the version counted; no newer versions are checked: the paper stays with
  what it has (the user: newer releases of other sources are left out until after sending) (lane 2 M6). F28 1.3's F-bound bullet: "In the table it duplicates other criteria; Example 6.5
  shows a case where it is stronger than Result 6.1." (lane 4 m7). Also: "Version 2.0" is Gordon's own label (GitHub
  release v2.0, Zenodo 10.5281/zenodo.24170597): the bibliography names it, 10.1 drops "we call" (lane 3 U4).
- R160 (check of the final-review fixes), the user, 2026-12-13: the 1.3 sentence counts the cases that only the
  highlighted results exclude, classical criteria and He and Wu's Theorem 3.2 included among the others: 102 (new
  macro from the data, with an assert), "... exclude 102 of the cases settled here that no other criterion excludes,
  classical or He and Wu's". The other R160 findings as the report proposes (W1 mN, W2 Appendix D row of Theorem 6.4
  back to no extra hypothesis, U1 to U3, M1 to M6; the floor of Result 7.1 stays removed: the source has none, lane 2
  M11).
- Other sources, one home (the user, 2026-12-15): the main text speaks of our work; other sources appear only (a) at a
  statement where we use their result (one credit) and (b) in 10.4's Table 5 (settled here / verified here / not
  settled here, with the kinds of others' evidence); the comparison with them lives only in C.4 and Table 16, "This
  paper" first. The 1.4 sentence leads with our records (from 7 November 2026) and their priority over Johnson's
  dataset (from 25 November). A review of the whole paper against this rule comes first; fixes are decided after it.
- Other sources, the review (`drafts/others-review.md`), the user's decisions 2026-12-15: O1 1.1's sources sentence
  neutral with names (He and Wu first; "Other recent public sources also decide cases open in version 2.0: ...";
  credits at statements; C.4 and Table 16 compare); O2 1.4 leads with us: "Our answers have been public in our
  repository since 5 November 2026, most of them since 7 November. For 13,834 of the 19,012 cases settled here, and
  for 51 of the 457 sets, our record is, as far as we know, the first public statement of the answer. Johnson's
  dataset, public from 25 November 2026, decides 18,997 of the cases settled here, 16,519 of them with Lean proofs;
  our record is earlier for 13,821 of them, and his for 2,156. Appendix C.4 compares every public source with this
  paper." (numbers by macros); the "formal certificates were given before" sentence moves to C.4 with the dates in
  order. O3 Table 16 restructured: This paper first, then by date (dates shown), first-record columns (cases, sets)
  after the source, a "claimed only" column beside Decides, a total row, a new caption. O4 Table 15: "also in ..." /
  "the set is Gokanakonda's [...]" instead of "public first", plus a table note pointing to Table 16. O5 the eight
  further results of Johnson's become short pointers "see also [...]" without description; the one repeated citation
  goes. O6 10.3's claim covers version 2.0 only; the sets' first records go to C.4. O7 Table 8's column "Other
  sources" with Table 5's wording. O8 "since 5 November 2026, most of them since 7 November". O9 one sentence in C.4:
  Johnson's preprints cite our repository and date its results to 5 to 7 November 2026, and his dataset claims no case
  as new. O10 C.4 gets the dates of all sources, their formal certificates, the sets' first records (28 / 110 of the
  141); the AI sentence adds "this paper, too, was produced with AI tools"; duplicate credits go; "first appeared" /
  "decided first" at statements become "see also" / "also decides"; the 519 of 532 agreement moves to C.4; "not
  checked by a person" goes from 10.4 (it is in the bibliography).
- Zenodo v1.1 with the existing release tool (`zenodo/release.py`), the user's decisions 2026-12-15 (dry run at
  signed-difference-sets/P2-v1: 19,124 cases, 18,642 none, 482 with a set, 3 beyond; 90 failures): Z1 the 87 cases
  that version 2.0 also decides get the method v1.0 gave them (a committed table key -> method code from v1.0's
  cases.csv); Z2 methods.tsv gains "onezero": Counting conditions, "Signed difference sets with one zero", after
  Delsarte, Goethals and Seidel 1971; Z3 Arasu-Gordon-Zhang 2021 leaves the README's references; Z4 VERSION 1.1,
  BASE_TAG signed-difference-sets/P2-v1, SNAPSHOT_TAG signed-difference-sets/data-v1.1, DOI 10.5281/zenodo.24943140,
  Johnson's v1.2 (10.5281/zenodo.24842630, 4 December) in the tool's version list; Z5 methods.tsv's names as in the
  paper (codes, cases and credits unchanged); Z6a the paper stays "in preparation; a later version of this record
  will link to it"; Z6b the README's Use of AI as in the paper, adapted ("this record"; without the dagger and
  printed-proof sentences); Z6c the title "Signed difference sets in abelian groups: Lean 4 proofs of nonexistence
  for 18,642 cases, and verified sets for 485", changes in a CHANGELOG.md in the package (v1.0, v1.1), the description
  with one line pointing to it.
