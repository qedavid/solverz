# The audit of 2026-12-03: everything decided or lying around, merged

Four inventories: `A-decisions.md` (161 rows: the structure review's decisions, the fix plan, the writing guide, each
against the text), `B-content.md` (about 185 rows: completeness decisions with the candidate queue, source check,
evidence log, support audit, findings), `C-loose-ends.md` (this conversation's log since 2026-11-29: 352 user
messages, 208 dialog answers; and the status records), `D-repository.md` (git and disk). A, B, C are agents' work,
read from the text; D is the main session's. Not audited: the conversation before 2026-11-29 15:00 (log
`6f845d3f-…`; its decisions went through the decision files that A and B cover).

Result in one line: of about 350 recorded decisions and items, about 240 are implemented or superseded; what is left is
below, merged and without duplicates. IDs in brackets say where the detail is (A: St/Mt/En/Cv/Hd/Vo/Ap/G/FP ids;
B: WP, U, P, F ids; C: L, R ids; D).

## 1. Text fixes that need no decision (the main session, one pass)

| # | Fix | Source |
|---|---|---|
| 1.1 | Lean index: a row for Remark `rem:johnsonA` ("not formalized"); check `rem:ramified` and give it its row | A G10, B a6, C |
| 1.2 | Appendix D's title: "Index of Lean names" | A Ap7/Hd10 |
| 1.3 | `main.tex`: MSC with Primary/Secondary and 11R18; keywords "circulant weighing matrix", "multiplier theorem"; PDF metadata (author now, title with the Introduction) | A Cv4, Cv5, C R17 |
| 1.4 | `tab:methods`: "Gordon" as a table note, not a column; its row heads without "in Lean" | A Cv20, Cv12 |
| 1.5 | `technical.tex:190`, `:428`: "let s be an integer with s² = …" in the decided form | A En4 |
| 1.6 | `prop:ownership`: (a), (b) for (i), (ii) | A En14 |
| 1.7 | Run-in heads on coined terms: "The divided contraction.", "The cube rule.", "Joining channels.", "Joins." | A Hd6 |
| 1.8 | "says nothing" (three places); "rules B, M, Z" in a row of the criteria table | A Cv31 |
| 1.9 | Labels E and N defined once (now three times); "computed, not formally verified" once | A Cv13 |
| 1.10 | "a set" for a signed difference set: say so once | A Cv34 |
| 1.11 | "contraction" and "cross-constant" as numbered Definitions | A En9 |
| 1.12 | Captions of three figures shortened; the four figures checked in grey | A Cv18, Cv21 |
| 1.13 | Openings of §6, §7, §8 to two or three sentences | A G2 |
| 1.14 | Six one-sentence search descriptions in theory sections: to pointers to Appendix B | A G20 |
| 1.15 | Appendix C.1: the tests "rule out none of the 650 cases with a set": add that 14 runs did not finish; "Only it" is an upper bound where another test did not finish | B a3 |
| 1.16 | §10.5 "a computation shows": name the computation or reword | B a4 (U4) |
| 1.17 | `credits.tsv`, row `doubling`: "mentioned by Arasu and Dillon" | B a6 (A1) |
| 1.18 | `searches.tex:101`: the short name "signed building sets" defined or replaced; `constructions.tex`: Appendix B "counts", not "lists", the doubling cases | B a6 |
| 1.19 | §11.4's key-check sentence: check it against `keycheck.json` | C R8 |
| 1.20 | Bibliography: one date format; `ipatov`'s note; `panasenko-shalaginov` completed; Tan's Result 2.3 or 2.6 (Tan 2018 is on disk); the McFarland thesis theorem number | A Cv10, Cv7, FP-2c, C R16 |
| 1.21 | The main session reads Appendices B and C line by line (it read A only), with B.2's paragraph on the cyclotomic case analysis | C R11 |
| 1.22 | The problem README's "about 360 modules, 12 hours" (now 2,948 modules, 92 h) | C R9 |
| 1.23 | The spike rule's proof: the period named exactly (noted in handoff item 2) | C |

## 2. Decided content that was never written

| # | What | State | Source |
|---|---|---|---|
| 2.1 | Five clauses on what does not work (the sixth, doubling, is written): plain contraction excludes none of 3,428 cases; line tomography on Z_(p^a) x Z_p none of 609; field descent at p = 2 needs 8 ∣ d; the limits of the alternatives modulo p; the bound p^j > 2c is sharp | decided 2026-12-01 ("one clause each at its statement; counts as macros"); the counts are old and must be re-derived first | B a1 (WP1.13) |
| 2.2 | The paragraph "How to attack a case" with its closing sentence "a rule's edge is a rich source", marked as a heuristic | the user said yes on 2026-11-30; the §10 writer dropped it as an unmarked rule of thumb | C L1, B a2 (WP4.7, F15) |
| 2.3 | A sentence on the partial-difference-set targets (2 exist, 43 do not, 13 unknown) | never decided | B d (WP1.10) |

## 3. Decisions for the user

Text and conventions:
- 3.1 Does Problem `prob:oneminus` stay? It covers 97 cases (25 open in every source), not the 258 quoted at the decision. [C L2]
- 3.2 Item 2.2: restore the "How to attack a case" paragraph (§10.2 or the Introduction), or leave it out? [C L1]
- 3.3 Results stated in running text without a number and not formalized (the rule on pairs of quotients in §10.5; p ∣ λ for a cyclic Sylow subgroup after `prop:maedge`; the M′ paragraph in §7; the Bose family sentence in §9; the cyclotomic sentence in §5): one sentence in §11.1 that only numbered statements are covered, or a mark at each? [B a5, C R12]
- 3.4 Theorem† `thm:lineblocks`: formalize the general form, or print the formalized form and drop the dagger? [D, handoff]
- 3.5 Small writer choices: Example `ex:doubling` with its two sets printed, or dropped; `prob:lander` replaced by the cleaner question of review R94; Corollary `thm:descent` in the mathematician's form (needs a small Lean lemma); the columns of `tab:reach` and `tab:overlap` made to match; references for the search methods of B.2 (none read); item 2.3; the clause on the alternatives modulo p in §11.5 (WP2.13). [C R7, R15, A Mt2, B d]
- 3.6 The sources of item 5 (`drafts/item5-sources.md`), with three points of the reports: `res:onezero` with a proof of its own instead of two unread sources; which Ma-Schmidt paper holds "Thm. 3.2"; a checked citation ready for §6's paragraph on Lander's conjecture. [C R4-R6]
- 3.7 The trim (112 pages plus the Introduction; target about 100): when; with it §4's three blocks, §10.6 (the divisible design graphs, the (4606,1536,512) search as a proposition or shorter), the contents page. [A AR1, Mt6]
- 3.8 The user's own read of the section PDFs (§3 to §12, appendices; the changed pages of items 1 and 3): still intended, or does the refuter check replace it? [A FP-D3, C L4]

Work and records:
- 3.9 The pause: does it include the hourly heartbeat? When do builds and experiments restart (item 6 needs them)? [C L3]
- 3.10 E26: finish its two cases (N839, N851) or close it as stopped. [C R13]
- 3.11 The 1,469 untracked generated Lean files and 7 solver files: per folder, commit or delete, before the archive. [D, B WP4.9]
- 3.12 "Compile Johnson's 70 Lean proofs and run his 94 scripts" (decided 2026-12-01 as "on the list", on none): when; the census class "formal proof elsewhere" rests on it. [A Cv15, C R1]
- 3.13 The main checkout's uncommitted setup of another problem (circulant weighing matrices). [D]
- 3.14 The conversation before 2026-11-29: audit it too, or trust the decision files. [C]

Release:
- 3.15 Johnson: write to him now (a draft exists in the log; no public address found) or after the preprint. [C L5]
- 3.16 Preprint timing, a last literature sweep before posting, and arXiv's endorsement for a first submission in math.CO (or a co-author who posts there: Gordon, or He and Wu). [C L8, R2, R3]
- 3.17 Follow-up on the cross-table results (Lean certificates, a separate note): on the list "Outside P2", or dropped. [C L6]
- 3.18 The rule that a recorded experiment may set its own per-case time limit: into the project rules (maintenance on main), or not. [C L7]

## 4. Lean and compute (paused; the candidate queue of 2026-12-01 and what was added since)

In the order of the priorities given so far: Johnson's Theorem A (key lemma, four cases; HIGH) · C112 (Z7 x Z49; 7 cases) · `thm:lineblocks` (see 3.4) · C115 (5 cases) · C113 step 2 (the check is built, 4 cases approved; N341's row never ran; 18 more cases and N27293/4) · the small batch of three paper-only claims · the fold of relative difference sets.
Builds owed: N36257 (rerun), QuotSplitRows.Part30, MFGRows 10/09/03, Klein3Rows 05-10, RigidRows 16/17, the 17 rows of E38, then the axioms scan.
Other compute on record: E34's 12 undecided cases; Q2 on N839, N851 (3.10); Reviews for E26, E28, E32; C71's B rows; the exact re-run of the 47 float cases; C78 G2, C57, C50, C54, C34, C58, C41; doubling targets and N24175; the ramified Turyn lemma; N28317 (needs a download).

## 5. Item 6, the new baseline (needs builds)

The ten approved cases into `solutions.md` (N28227 among them; Koval needs a bibliography entry), after the axioms check of `Batch11.lean` and a root build; check C113's four cases (N16674, N16721, N41357, N61286, "Solutions pending the user") against the ten. 4ndrxxs' 21 cases into their census class, and with it the three sentences that say "we have not compiled the formal proofs of other sources" (`census.tex`, `tables.tex`, `method.tex`), said once (A Vo5). `solutions.md`'s notes on Feng, Momihara and Xiang (Z20 "ours (E10)"; "FMX 2015" twice). `papers/_papers.md`'s row for P2. Then the new baseline tag.

## 6. Item 7, the Introduction, abstract, title, end matter: what waits for it

The transfer overview with its table (`drafts/fix/intro-material.tex`, `tab:carryover`) · Theorem 1.1 as prose and the family table · the related-work paragraph with the priority and "found independently" accounts (Masselot, Gokanakonda, 4ndrxxs, Johnson, the ProofXiv notes) · Gordon 2022 as the origin of signed difference sets · how strongly it says Hall's theorems fail · the sentence "proved once for every finite abelian group" (overstated: Appendix A has criteria for single groups) · the figure before and after (`fig:open`) · one sentence pointing to the conventions of §11.1 · the title and the headings · the use-of-AI statement (now a printed TODO), acknowledgements, availability · the ten uncited bibliography entries: used or deleted · the PDF title.

## 7. Items 8 to 10: additions

Item 8 (refuter): also the sentence that Wilbrink's proof carries over; `prop:divided` part 1 and `thm:planar` against their Lean statements; Appendices B and C if 1.21 leaves doubts.
Item 9 (final night): the timed build of the whole library, the axioms scan, `size.py`, `keycheck.py`.
Item 10 (release): the archive DOI and the cover letter (which parts can be a supplement); Gordon (the stored sets of v1.2, the 14 corrections, the four relative-difference-set entries, the cross tables, co-authorship); the contacts (Johnson, Masselot, Gokanakonda, 4ndrxxs); push (151 commits) and merge; note at the merge and for the archive: the branch's history holds three copyrighted paper texts (the user decided not to rewrite history).

## 8. Records to clean (24 stale entries; the main session, one pass)

`state.md` (the lines of 2026-12-02 that describe done or stopped things as open; the old "Needs the user" block; the list of 2026-11-23) · `open-items.md` ("Running", the "Paper" list, entries already handled) · `roadmap.md` (§1's unticked boxes that are done, §0's history, decided "open questions", §2 "waiting for memory") · `handoff.md` (item 2 "IN PROGRESS", item 3 "STILL TO WRITE", "111 pages") · `papers/_papers.md` (P2's row) · `journal.md` (R129 not journaled; a "pending" entry) · `experiments/E26/README.md` ("pool ended") · `claims/C12.md`, `C30.md` (two status lines) · `appA-carry.md`, `appBC-report.md` point 6 (decided or done).
