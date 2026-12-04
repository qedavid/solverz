# Handoff (2026-12-02 evening): where P2 stood then (history)

**Superseded by `drafts/plan.md` (2026-12-04).** Items 1 to 4 are done; items 5 to 10 are steps of that plan.

Read first after a context reset: this file, then `papers/P2/roadmap.md` §1, `drafts/review-decisions.md` (the end:
"Decisions after the rewrite"), `drafts/fix/appA-carry.md`, `drafts/open-items.md`, `state.md` (top). The earlier
note is `drafts/handoff-2026-12-01.md` (history).

## Working mode (the user)

- One by one, decisions in AskUserQuestion dialogs; a question is answered in prose first; do not rush.
- Agents only with the user's go, at most three at a time; Fable for mathematics, Opus (xhigh) for prose and tables;
  spread Fable's usage (one Fable writer at a time). A writer stopped by the usage limit is resumed with SendMessage.
- Keep 4 GB RAM free; one heavy Lean build at a time. Commit after every step; pushes and Solutions need the user.
- The field's way (Gordon, Schmidt, Tan) is the standard for presentation.

## Where the paper stands

- The fix pass (`drafts/fix-plan.md`) has rewritten everything except the Introduction: §2-§12 and Appendices A-C
  are in the new style and in `build/main.pdf` (111 pages then: core pp. 1-64, Appendices A-D pp. 65-106, references
  pp. 106-111). The frozen old draft is the tag `signed-difference-sets/P2-pre-fix` (`build/main-pre-fix.pdf`).
- §2 was iterated with the user and is the accepted standard; the guide is `drafts/writing-guide.md`.
- Checked line by line by the main session: §2-§9. Read in part: §10 (first two thirds), §11 (opening), §12 (all).
  NOT checked line by line: Appendix A (only its statement list and the new Theorem `thm:epattern`). Part 2 of
  Appendix A rewrote the hypotheses of about eight statements into forms its writer calls equivalent
  (`drafts/fix/appA2-report.md`, "Hypotheses rewritten").
- One PDF per section is in `build/sections-pdf/` (sent to the user 2026-12-02); the user has not given feedback on
  §3-§12 yet.
- Length: the user's target is about 100 pages, a core of about 60 and appendices of about 40, everything in one
  paper. **The user does NOT want to slim the paper yet** (2026-12-02 evening). The trim proposal is kept below for
  later; do not apply it without the user's word.

## The open list, in order (the user: write it down, then we go through it one by one)

1. **DONE 2026-12-02 evening (the user reads the changed pages: `build/item1/P2-item1-changed-pages.pdf`): apply the six
   decisions of 2026-12-02** (`drafts/review-decisions.md`, end): the sentence on the cyclotomic
   version after the proof of Theorem `thm:slice` (§5); the remark on Johnson's Theorem A in §7 after Remark
   `rem:ramified` (text: `drafts/fix/s07-report.md`, part 5, point 10); one neutral credit clause at the statements
   that have a precursor in a preprint or repository (list: the reports' part 3; Gokanakonda at `thm:rdscomb`(a),
   `rem:nl`, Turyn's congruence for H = G, j = 1; 4ndrxxs at `thm:slice`, `cor:ruleP`, `thm:ruleR`; the ProofXiv
   notes at `thm:parity` and others); the signed-Lehmer classification as a Proposition† in §9.4 (C114, R126's
   wording). Written: the sentence after the proof of `thm:slice`; Remark `rem:johnsonA` (§7, with the macro
   `	heoremAExcluded` from `data/census/constants.tsv`); clauses at `thm:parity` (proofxiv-b Thm 1, proofxiv-a
   Prop 5.1), at the case j = 1 of `thm:turyn` (Gokanakonda Thm 3.1), at `thm:slice`, `cor:ruleP`, `thm:ruleR`
   (4ndrxxs; their statements read in their repository, `F:\WIN_DATA\leannb`), at `rem:nl` and `thm:rdscomb`(a)
   (Gokanakonda Thms 2.2, 2.4), at `thm:planar` (proofxiv-b Cor 2); Proposition† `prop:lehmer` (§9.4; its sets
   re-checked by direct correlation at 73, 89, 601, 1289, 4201, 87641, 26041); bib entries `li-momihara`,
   `huczynska-kalayci`. Not credited at statements, by the decision's rule (cases, not theorems): Masselot's and
   Johnson's sets, Johnson's claims. Still to do for it at item 4: `prop:lehmer` and `rem:johnsonA` in the index.
2. **DONE 2026-12-02 night, no error found: the main session's check of what it had not read:** Appendix A (part 2's rewritten hypotheses first:
   `prop:ruleT`, `prop:spike`, `prop:splitsearch`, `thm:dichotomy`, the joins, `prop:halvedjoin`, `prop:twoadic`),
   the rest of §10 and §11.
   Done (2026-12-02 night). Checked line by line against the frozen statements, each equivalent and each
   proof re-derived, no error found: `eq:pcount`, `thm:confinement`, `prop:levels`, `thm:intchannel`,
   `prop:splitsearch` (with the Z_140 sentence), `thm:z3z3`, `prop:ownership`, `prop:ruleD` (C = p(p-1)m^2),
   `thm:dichotomy`, `prop:ruleT`, `prop:join2`, `prop:join4`, `prop:join8` (a), (b) (identity re-derived),
   `prop:halvedjoin`, `prop:oddfibre`, `prop:twoadic`, `prop:spike`. One remark for the polish: in `prop:spike`'s
   proof the period is t^{-1}d, which generates the same subgroup (the period group is t-invariant). Also checked, no error: `prop:amnoncyclic` (a)
   (the proof of `thm:signedam` with gamma^2 = +-p; the three consequences re-derived) and (b) (Arasu-Ma's
   Proposition 2.3 read on disk: it needs no lambda = 0), `prop:klein`, `ex:twist` (both cases recomputed),
   `prop:fibreres` and `prop:crosslink` (statements equal to the frozen ones). `prop:orbitfibres` and `thm:periodpair`: equal to the frozen statements.
   PART 1 (A.1-A.3) checked line by line as well, every proof re-derived, no error: `thm:planar`,
   `thm:pdsconverse`, `cor:fullweight`, `prop:exp27`, `thm:twotorsion` (the case analysis w = 0 or w = M = 8
   recomputed), `prop:marked`, `ex:n464`, `thm:defect`, `eq:blockinv` with `prop:blockB`, `prop:blockM`,
   `prop:blockZ`, `prop:blockquot`, `thm:edge`, `cor:edgeblocks`, `thm:rulee`, `prop:sc2`, `prop:modqsplit`
   (`thm:epattern` earlier). APPENDIX A IS DONE: no mathematical error found. Not checkable from disk: the
   Leung-Schmidt remark's Theorems A and B (item 5). The rest of §10 (10.5, 10.6) and §11 (11.2-11.6) read as well: the worked
   certificate (45,37,21), the two generator errors, the (4606,1536,512) paragraph and its nine orbits recomputed;
   nothing wrong. Note for item 4 or the polish: §11.5 names only `rem:c7c49` among the daggers.
3. **DONE 2026-12-02 night, all five (the doubling paragraph is in Appendix B.3 with a pointer in §9.3; macros
   `\doublingCases` = 26, `\doublingHalvedExists` = 18, `\doublingHalvedOpen` = 6, the two twin-prime-power cases
   named in the text; the old record's 37 and 8 were counts of an earlier state and of the sets found, and are not
   printed; no claim on the T-searches is made). Earlier note: four of five (the user decided each): written: the split of He and Wu's count in §10.1
   (45,361 by criteria + 3 by constructions; their abstract says the same, so the count is theirs and the hedge
   'our count' is gone; the agent's result: `scratch/hewu3/report.md`, also `reviews/R33.md`); the fold of relative
   difference sets in §10.6 (the four entries RDS(469,n,208,92/n), n even, verified as Open in the local clone of
   Gordon's RDS table, commit ed71b70; marked not formalized; bib `gordon-rds-db`); the sentence on p-groups with
   n a power of p in §10.5 (macro `\openSamePrime` = 50); a sixth open problem `prob:oneminus` in §12 (macros
   `\oneMinusNotSettled` = 97, `\oneMinusOpen` = 25: the recorded 258 was a count of an earlier state).
   Written since (round 1 and item 3): 'what doubling does not reach', a short paragraph in Appendix B.3 with a one-clause pointer in
   §9.3 (the user's decision); its counts (37 cases with a halved set, T found for 8) are from old records and
   must be re-derived from the data first. Original entry: sentences decided earlier but not written** (no macro or no fixed wording): what doubling does not reach
   (WP1.13); the 258 open cases with one coefficient −1 (macro `\oneMinusOpen`); the existence frontier (WP1.12);
   the note on the 3-case difference to He and Wu's own count; RDS(469, n, 208, λ) (wording, and whether the RDS
   fold is formalized).
4. **DONE 2026-12-02 night (the user's go).** The criteria table: no Lean-name column, the statements' titles as row
   names, current family titles; the sets' tables: neutral captions and wording, 'New here', version 2.0 for the
   date, source check D4, X1, X2; FMX 2016 as the first public record of eleven sets in both scripts' data
   (`data/census/literature.tsv`, `first_public.tsv`: `\oursFirst` -3, `\johnsonFirst` -7); the family figure
   without section numbers, 'not settled here'; the bibliography (no undefined key; the ProofXiv notes by platform
   with the neutral note; ten uncited entries left in the file for the Introduction: almnr, dissett, gordon-26,
   hall47, jedwab-li, kohnert, mcfarland-ma90, mcfarland-rice, mcfarland89, polhill08); the Lean index (137 rows:
   every numbered statement; Results as published point to their Corollary; a note at each dagger); §11.5 lists
   all daggers; the nothing-lost check (all 147 statements and tables of the frozen draft are in the paper or
   dropped by a recorded decision; `tab:carryover` waits for the Introduction); no overfull box. NOT done here:
   the 4ndrxxs sub-class (item 6), `uildFullHours` (item 9), `fig:open` (the Introduction). Original entry:
   **Mechanical assembly:** the scripts of the generated tables and of the family figure (`overview.py`: no "Lean
   name" column, row names without rule letters, caption; `existence.py`: captions, "version 2.0" for the date,
   `credits.tsv` part letters and the FMX first-public data; `figures.py`/`sieve.py`: section numbers, "not settled
   here"; `census.py`: `tab:smallest`); the bibliography (entries `li-momihara` arXiv:2507.18045 and
   `huczynska-kalayci` arXiv:2605.19596 missing; full names; the ProofXiv entries by platform, Vo8; duplicates;
   Cv7, Cv10); the Lean index (kinds, new rows, notes at the daggers; `appendix.py`); the statement map's check
   (`drafts/fix-map.tsv` needs its destinations updated first); `fig:open` is undefined until the Introduction.
   Everything collected for this step: `drafts/fix/appA-carry.md` and each report's part 4.
5. **Sources never read by us** (the writers kept the frozen wording with "see"; each report lists them under
   "published form not checked"): Turyn 1965, McFarland 1990, Ma's thesis, Iiams-Liebler-Smith and Iiams, Arasu-Ma
   1998, Leung-Schmidt 2005, Johnsen 1964, Wallis-Whiteman, Arasu-Seberry, Arasu-Bayes-Nabavi,
   Delsarte-Goethals-Seidel, Arasu-Jungnickel-Ma-Pott, Calderbank-Kantor, Schmidt's lecture notes, and others. The
   rule was "read or removed" (Cv7). **The user decides:** fetch them, or accept "see" citations for classics.
6. **A new baseline:** the ten approved cases into `solutions.md` after `lake env lean
   problems/signed-difference-sets/scratch/r-batch11/Batch11.lean` (from the worktree root, needs 8 GB free) and a
   root `lake build --wfail`; 4ndrxxs' 21 rows into the census sub-class "formal proof elsewhere, compiled here"
   (R130 SURVIVES; `census.py`, `cases.tsv`); then a new baseline tag, and every number regenerates.
7. **Introduction, abstract, title and the end matter (C11):** planned with the user, written by a Fable agent.
   It takes back what has no home now: the transfer overview with its table (`drafts/fix/intro-material.tex`), the
   related-work paragraph with the credits collected in the reports, the before-and-after figure (`figures/open`),
   the family table; one sentence pointing to the conventions in §11.1; the use-of-AI statement, acknowledgements,
   availability (St9). Title and the Introduction's headings are decided here (Cv1, Hd8).
8. **Refuter check per section:** each statement against its Lean theorem (the restated ones first: halving,
   doubling, the interval bound, the block structure's generality, `thm:epattern` without a dagger), each number
   against its data, each credit against its source; the printed sets; the proof for Z7 x Z49. Recorded as Reviews;
   then status `checked`.
9. **Proofreading against the guide; the final night** (clean timed full build, axioms scan, `size.py`,
   `keycheck.py`; macros `\buildFullHours`, `\buildMachine`).
10. **The user's approval, then release** (version PDF and tag, archive, arXiv, venue, contacts, push, merge, README).

Optional, open with the user: the two model papers for the guide; the user's own review of the section PDFs.

## Beside the paper

- Lean list with priorities (`drafts/open-items.md`, top of "Compute / Lean list"): Johnson's Theorem A (key lemma,
  four cases; HIGH); C112 (Z7 x Z49); `thm:lineblocks` in the generality printed; C115; the remaining C113 rows; the
  small batch of three paper-only claims (low).
- STOPPED by the user on 2026-12-02 about 21:00 (restart only on the user's word; commands in `state.md`). Before that: waiting for memory since the morning of 2026-12-02 (about 11 GB free, they need 14): the heavy lane
  (`scratch/night1/heavy.sh`: N36257 was killed by the RAM watchdog and has to be rerun; then
  QuotSplitRows.Part30, MFGRows 10/09/03; then `ax_batch2.out`) and E26's pool (two Q2 cases left; its
  `experiments/E26/complete/runs.tsv` is uncommitted until it ends). The 17 line-tomography rows (E38) wait too.

## The trim proposal (NOT to apply yet; from about 114 pages with the Introduction to about 100)

Core, about 5 pages: the contents page; the "compare" and credit paragraphs of §4, §7, §8 tightened; two figures
(halving, the (9,8,−1) example); in §7 the paragraph on McFarland's general form and the hand check of the second
Johnsen example; in §10 the paragraph on divisible design graphs. Appendices, about 9 pages: the criteria table
without the "Lean name" and "Hypothesis" columns; the parameters table in three columns or only the new parameter
sets; shorter notes in the sources table; the index in two columns; the writers' own cut lists for Appendix A.
Not to touch: statements and proofs of §2-§9, the printed counterexamples, the Z7 x Z49 proof, every criterion of
Appendix A that settles cases.

## What left the paper in the rewrite (so that nothing is forgotten)

Recorded word for word in `drafts/fix/sNN-report.md` (part 3), `appA1-report.md`, `appA2-report.md`,
`appBC-report.md` and `drafts/fix/trim-cuts.md`: counts after results, Lean names, priority and date sentences,
search logs, written-out proofs of known theorems, Table 5, Figure 1 and the slice figure, five of the ten open
problems (tasks), citations nobody read, the remark on Z[ζ_h] (one sentence returns), three small paper-only
claims (on the Lean list).
