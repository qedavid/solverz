# P2 roadmap: from draft to release

Every remaining step to release, in order, with its dependencies and status. The decisions behind each item are in
`drafts/completeness-decisions.md` (WP1–WP5), the paper's rules and section plans in `frame.md`, the merged work list
in `drafts/completeness.md`. Tick an item when it is committed; add the commit.

Status: `[ ]` open · `[~]` running · `[x]` done.

## 0. Where we are (2026-12-04 evening)

**The current plan is `drafts/plan.md`** (agreed with the user 2026-12-04; phases A to E, the user's steps marked). It
supersedes the steps below, which stay as history: a box not ticked there is done or a step of the plan.

### As of 2026-12-02 22:45

- **Now:** items 1 to 4 of the open list (`drafts/handoff.md`) are done: the evening's decisions and the five
  decided sentences are in the text, Appendix A and Sections 10-11 are checked by the main session (no error), the
  generated tables, the figure, the bibliography and the Lean index are assembled. `build/main.pdf`: 112 pages,
  no undefined citation, no overfull box. Everything is paused by the user (no agent, no build, no experiment).
- **Waiting for the user:** item 5, the sources never read (`drafts/item5-sources.md`: 17 to fetch first, with
  DOIs; `tan26` has no source in our records); the go for item 6 (new baseline: needs Lean builds).
- **Then, back on this roadmap:** item 6 = §2 (results folded in, new baseline tag); item 7 = C11 (Introduction,
  abstract, title, end matter); item 8 = the refuter check per section; item 9 = the final night; item 10 = §3
  Approval and §4 Release.

Earlier entry (19:30):

- **Now:** everything except the Introduction is rewritten and in `build/main.pdf` (111 pp.). Six decisions of this
  evening (`drafts/review-decisions.md`, end) wait to be applied. The open list, ten items in order, is in
  `drafts/handoff.md`; the user goes through it one by one. Length: about 100 pages (core 60, appendices 40), one
  paper; no slimming yet (the trim proposal is in the handoff).
- The entries below are the history of 2026-12-01 and the night.


- Done today: §9 restructured; §10 written; §11 open problems; appendices A-D (B1); credit and bibliography checks; support audit and its evidence records (E26-E33); records cleanup (WP3); Johnson v1.0 credits; Gordon's stored sets (real v1.2 errors, fixed in v2.0); lit checks (FMX 2016 for the O35/O36 series; E6's four signed sets unknown in print); PDS lookup (N28227 reachable); McFarland's M-form proved on paper (not new); root README on main has a Papers table.
- `build/main.pdf` (85 pp.) is current up to B1.
- **For the user to review** (since §9's first version): §9 pp. 40-50, §10 pp. 50-53, §11 pp. 53-54, App. A-C pp. 57-80; small credit changes in §4 (thm:turyn heading, thm:rigid), §5 (4ndrxxs), §6 (Theorem A sentence), §8 (Gokanakonda, prop:exp27, Ebert).
- **Open decision:** the 47 'float' cases (35 + 12 of the 65 E->N downgrades; float enumeration with 1e-6 slack, judged safe by R53/R58): N now with an exact re-run, or E (529 vs 576).
- **Next, tomorrow:** fold in the night's results; then B2 (main-text edits: WP1 items, the audit's U items, the evidence log's 15 wording items incl. the four false 'only this criterion' examples, B1's pointer list, the lit-check sentences); then step 4 (baseline).
- Optional fetches for the user (DOIs in drafts/credit-checks-log.md): FLSS 2014, Davis-Jedwab 1997, Dillon 1985, Arasu-Dillon 1999, Gordon 2022 JACO.

- §9 titled 'Application to Gordon's table' (the user, 2026-12-01); §9's draft accepted for now. The unsure or unchecked points (open labels, one-engine results, unread sources) can be finished during submission and review, not necessarily before Gordon gets it.

- §10 Formalization accepted as a draft (the user, 2026-12-01).

- §11 Open problems accepted as a draft (the user, 2026-12-01); its items update after the night's results (4ndrxxs, Theorem A) and B2's Lander fix.

- **End of night 1 (2026-12-01 evening), where we are:** §9 (titled 'Application to Gordon's table'), §10, §11 and the appendices accepted as drafts; the structure review (drafts/structure-review.md) and the refuter pass on the 11 new cases run; then the appendix reorder and B2. Night results: drafts/night1-results.md; decisions: drafts/completeness-decisions.md (end); new claims C113-C115, reviews R122-R128.

- **Handoff 2026-12-01 ~21:40:** `drafts/handoff.md` (current step, decisions, inputs of the fix pass, waiting results).

- **2026-12-01 22:45:** the structure review is fully decided; the fix pass has started (`drafts/fix-plan.md`): the draft is frozen (tag `signed-difference-sets/P2-pre-fix`), §2 is rewritten and waits for the user's feedback (`build/main.pdf` pp. 4-8); after §2, agents write the other sections in waves with the user's go. Line tomography recorded as E38 (lists certified for the 29 rows, no row built).

- **2026-12-02 01:15:** §2 accepted by the user as the working standard; the writing guide (`drafts/writing-guide.md`), the statement map and the per-section item lists exist; wave 1 (§3, §4, §5) is rewritten and in the paper, under the user's review; wave 2 (§6 Field descent, §7 Multipliers, §8 Combining several quotients) is being written. 4ndrxxs' repository compiled; our 21 rows follow from their theorem (R130 SURVIVES); the census change is open.

## 1. The fix pass (replaces the old steps B2 and "writing"; plan: `drafts/fix-plan.md`)

After the appendices (B1) the user asked for a structure review (`drafts/structure-review.md`, 108 findings, all
decided in `drafts/review-decisions.md`). Its decisions turned the planned main-text edits (B2) into a rewrite of
every section in the field's style: the fix pass. Inputs, tools and records are in `drafts/fix/` (the writers' brief
`README.md`, work orders `sNN-order.md`, item lists `items-*.md`, reports `sNN-report.md`, the statement map
`drafts/fix-map.tsv`, the guide `drafts/writing-guide.md`). The frozen draft is the tag
`signed-difference-sets/P2-pre-fix` (`build/main-pre-fix.pdf`).

- [x] Structure review decided (2026-12-01). EJC layout without the journal's marks.
- [x] Preparation: freeze, statement map, item lists, guide, brief, single-section build, statement comparison.
- [x] §2 Preliminaries, written in the main session, iterated with the user, accepted as the working standard.
- [x] Wave 1 (2026-12-02): §3 Counting conditions, §4 Self-conjugacy and character values, §5 Primes dividing n
  exactly once. Read line by line by the main session; in the paper. [ ] The user's review.
- [x] Wave 2 (2026-12-02): §6 Field descent, §7 Multipliers, §8 Combining several quotients. Read line by line; in
  the paper. [ ] The user's review.
- [ ] **The length** (see below): decide before wave 3 what leaves the paper or moves.
- [x] §9 Constructions, §10 Application to Gordon's table, §11 The Lean formalization, §12 Open problems
  (2026-12-02, all inside strict budgets; in the paper, 111 pp.). [ ] The user's review.
- [ ] Appendix A Further criteria in two parts (Fable, one after the other) and Appendices B (searches), C (tables)
  (Opus): being written. Appendix D (index) is generated; its title and place change at assembly.
- [ ] Then measure the whole paper (the user's baseline; target about 80 pages).
- [ ] Assembly: numbering, cross-references, the scripts that write tables and macros, bibliography (Cv7, Cv10),
  captions, the map's check that nothing is lost, the drop of Table 5 and the holding file.
- [ ] §1 Introduction, abstract, title (C11): planned with the user (main results, family table, method, related
  work with the credits collected in the reports, conventions with the dagger), written by a Fable agent.
- [ ] Refuter check per section (statement against Lean, number against data, credit against source), recorded as
  Reviews; then status `checked`.
- [ ] Final polish against the guide; final night (clean timed build, axioms scan, `size.py`, `keycheck.py`).

### The length (found 2026-12-02; decided that evening: about 100 pages, core 60, appendices 40, one paper; no slimming yet)

Decided target (St1): one paper of about 45-60 EJC pages, 20,000-30,000 words in all. Measured after waves 1 and 2:
§2-§8 are 19,785 words on 46 pages (§2 1,660; §3 1,005; §4 4,975; §5 2,136; §6 1,894; §7 4,358; §8 3,757); every
writer was about 20 per cent over its budget (hypotheses restated in each named statement, Result + Corollary
pairs, the printed counterexamples, proofs completed). Projection: main text near 30,000 words and 70 pages, the
appendices on top (the further-criteria appendix alone has 10,700 words today). The rewrite fixes form and
structure; it does not shrink the paper. Shrinking needs a decision on content: what moves to the appendix, to an
online supplement or out.

**Decided (the user, 2026-12-02):** a long paper is accepted, about 80 pages with everything in it (it carries a
whole body of theory into a new setting); no supplement and no second version for now. What goes is what no
reader misses: proofs of known theorems, hypotheses written out repeatedly, a fact printed twice, sentences on how
a criterion is run as a search, retellings of cited papers, second examples (now in `drafts/writing-guide.md`,
"Nothing twice"). First trim pass on §3-§8 (2026-12-02): 18,131 -> 17,413 words, 120 -> 118 pages; the cut text is
kept in `drafts/fix/trim-cuts.md`. Still to do: the credit and "compare" paragraphs of §4, §7, §8 tightened one by
one; the appendix of further criteria brought to the new style (wave 3); strict budgets for §9-§12; side material
only with the user's word (the paragraph on McFarland's general form, joining channels, the figures).

### The baseline (2026-12-02, the guide applied to everything except the Introduction)

111 pages. Main text §2-§12: 26,063 words on pp. 4-64 (61 pages). Appendix A Further criteria: 10,022 words on about
20 pages (part 1 3,736 words; part 2 6,286 words, which did NOT shrink: the frozen part had 6,341; one statement
with a dagger was added for C115 and several proofs were completed). Appendix B 1,663 words (4 pages), Appendix C
800 words and the tables (11 pages), Appendix D the index (about 3 pages), references. Against the target of about
80 pages the paper is about 30 pages over; the appendices are 38 of the 111 pages.

Not yet checked line by line by the main session: Appendix A (only its statement list and the new Theorem
`thm:epattern` were checked). Part 2 rewrote the hypotheses of several statements into forms its writer calls
equivalent (`drafts/fix/appA2-report.md`, "Hypotheses rewritten"; `prop:ruleT`, `prop:spike`, `prop:splitsearch`,
`thm:dichotomy`, the joins, `prop:halvedjoin`, `prop:twoadic`): these need the check first, before the user relies
on the appendix.

### Open questions for the user (collected from the waves)

Decided 2026-12-02 evening (`drafts/review-decisions.md`, end): the length; Johnson's Theorem A (remark in §7, Lean with
high priority); credits (one neutral clause at the statement); the signed-Lehmer classification (Proposition†); the
cyclotomic sentence; the small paper-only claims (Lean list). Still open of the list below: §4's three blocks, the
model papers.

- The length, above. §4: three blocks could move to the appendix (quotients of exponent 2, 3, 4; McFarland's
  descent; the character-value corollary).
- Johnson's "Theorem A" remark: in §7 (a ready text is in `drafts/fix/s07-report.md`, part 5, point 10) or only in
  the Introduction's related work (its source is a non-archival deposit).
- Credits to preprints and repositories left the theory sections and are collected in the reports for the
  Introduction. One of them needs care: by the old text 4ndrxxs had the large-primes bound (Corollary `cor:ruleP`)
  and the first statement of the multiplier theorem for p || n (Theorem `thm:ruleR`), not only the diagonal case of
  the slice congruences. How prominently the Introduction says so is decided at C11.
- §5: the slice figure is out; §8: Theorem `thm:lineblocks` and the proposition on Z7 x Z49 carry a dagger.
- The two model papers for the guide (Leung-Schmidt 2016, DOI 10.1016/j.jcta.2015.11.005; Nelson-Swartz,
  arXiv:2507.23039): optional now.

## 2. Results and compute beside the fix pass (list: `drafts/open-items.md`)

- [ ] The ten approved cases into `solutions.md` after `scratch/r-batch11/Batch11.lean` and a root build; then a new
  baseline tag (every number regenerates).
- [ ] 4ndrxxs' 21 rows into the census sub-class 'formal proof elsewhere, compiled here' (R130 SURVIVES).
- [ ] Heavy Lean builds (N36257 to rerun; QuotSplitRows.Part30, MFGRows 10/09/03 waiting for memory), line
  tomography rows (E38), C113 rows, C115, C112 in Lean, the rest of the list.
- [ ] E26's pool: commit `experiments/E26/complete/runs.tsv` and update its README when it ends.

## 3. Approval

- [ ] The user approves; `P2-v1.pdf` committed, tag `signed-difference-sets/P2-v1`; `_papers.md` status `approved`.

## 4. Release (the user decides each)

- [ ] Venue: arXiv first, which journal (revision decision 45).
- [ ] Zenodo archive (code, Lean, data at the tag) with a DOI; cite it in §10.
- [ ] Contacts with the preprint: Gordon (co-author question, the 14 corrections still open in v2.0, the v1.2 stored-set
  confirmation, the RDS(469) and cross-table results), Johnson, Masselot, Gokanakonda.
- [ ] Root README on main (Papers table, done 2026-12-01: title links to the P2 folder): switch the link to `P2-v1.pdf`, drop "(draft)", update the summary's numbers.
- [ ] Push and merge into main.

## Outside P2

- Follow-up (P3 candidates): C62's 249 cases, C68, C74, C79, C84, C76 at p = 2, 3, the one-minus-sign structure, the
  Lander link if the test shows a route, NL family in Lean, Theorem A's Lean lemma if not done for P2.
- Main-folder maintenance: the RAM watchdog into the repo's tools; the refuter agent's rule "paper texts stay in
  scratch".
